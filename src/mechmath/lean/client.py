"""HTTP client and verification helpers for the Lean server."""

from __future__ import annotations

import uuid

import requests
import tenacity
from loguru import logger


class Lean4Client:
    """Small client for the Lean verification HTTP API."""

    def __init__(self, url: str, api_key: str | None = None, timeout: int = 300):
        """Create a Lean server client."""
        self.url = url
        self.api_key = api_key
        self.timeout = timeout

    def one_pass_verify(self, code: str, infotree_type: str | None = None) -> dict:
        """Verify one Lean code string using the batch endpoint."""
        codes = [{"code": code, "custom_id": str(uuid.uuid4())}]
        json_data = {
            "method": "one_pass_verify_batch",
            "codes": codes,
            "timeout": self.timeout,
            "infotree_type": infotree_type,
        }
        response = self._query(json_data)
        if "results" in response:
            assert len(response["results"]) == 1
            response = response["results"][0]
        return response

    def _query(
        self,
        json_data: dict,
        n_retries: int = 10,
    ) -> dict:
        @tenacity.retry(
            stop=tenacity.stop_after_attempt(n_retries),
            wait=tenacity.wait_exponential(multiplier=1, min=1, max=10),
            before_sleep=lambda state: logger.exception(
                state.outcome.exception(),  # type: ignore
            ),
        )
        def query_with_retries() -> dict:
            headers = {
                "Content-Type": "application/json",
                "Accept": "application/json",
                "Authorization": f"Bearer {self.api_key}",
            }
            method = json_data["method"]
            response = requests.post(
                f"{self.url}/{method}",
                headers=headers,
                json=json_data,
                timeout=self.timeout,
            )
            response.raise_for_status()
            return response.json()

        return query_with_retries()


def is_error(
    feedback: dict,
    accept_sorry: bool = True,
    return_error_messages: bool = False,
):
    """Check if the feedback contains an error.

    Args:
        feedback: The feedback from the lean4 client is a dictionary.
        accept_sorry: Whether to accept the sorry.
        return_error_messages: Whether to return collected error text.
    """
    if "error" in feedback:
        return (True, feedback["error"]) if return_error_messages else True

    if "stderr" in feedback:
        return (True, feedback["stderr"]) if return_error_messages else True

    has_error = False
    error_data_values = []
    sorry_data_values = []

    if "messages" in feedback:
        error_data_values = [
            message["data"]
            for message in feedback.get("messages", [])
            if message.get("severity") == "error"
        ]
        has_error = bool(error_data_values)

        if not accept_sorry:
            warning_data_values = [
                message["data"]
                for message in feedback.get("messages", [])
                if message.get("severity") == "warning"
            ]
            sorry_data_values = [
                warning_data
                for warning_data in warning_data_values
                if "declaration uses 'sorry'" in warning_data
            ]
            has_error = has_error or bool(sorry_data_values)

    if return_error_messages:
        return has_error, error_data_values + sorry_data_values
    return has_error


def verify(
    code: str,
    lean4_client: Lean4Client,
    accept_sorry: bool = False,
    infotree_type: str | None = None,
) -> tuple[bool, dict]:
    """Verify Lean code and return a success flag plus raw server response."""
    try:
        res = lean4_client.one_pass_verify(code, infotree_type)
        ok = res.get("error") is None and not is_error(
            res["response"], accept_sorry=accept_sorry
        )
        try:
            from mechmath.observability import RunRecorder

            rec = RunRecorder.instance()
            if rec is not None:
                rec.record_lean(
                    op="verify",
                    code=code,
                    response=res,
                    meta={"accept_sorry": accept_sorry, "ok": ok},
                )
        except Exception as rec_e:
            logger.debug(f"RunRecorder.record_lean skipped: {rec_e}")
        return ok, res

    except Exception as e:
        logger.error(f"Error when verifying code: {e}")
        return False, {}

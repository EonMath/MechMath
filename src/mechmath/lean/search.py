"""Search helpers for Lean theorem lookup services."""

import difflib
import json
import urllib.parse
import urllib.request
from typing import Any

import requests


def leandex(query: str, num_results: int = 5) -> list[dict[str, Any]]:
    """Search for theorems and definitions using leandex.

    Args:
        query (str): Search query
        num_results (int, optional): Max results. Defaults to 5.

    Returns:
        List[Dict] | str: Search results or error msg
    """
    url = "https://leandex.projectnumina.ai/api/v1/search"
    params = {
        "q": query,
        "limit": 30,
        "generate_query": True,
        "analyze_result": True,
    }
    headers = {
        "accept": "text/event-stream",
        "user-agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) "
            "Chrome/141.0.0.0 Safari/537.36 Edg/141.0.0.0"
        ),
    }

    try:
        data = ""
        with requests.get(
            url,
            headers=headers,
            params=params,
            stream=True,
            timeout=20,
        ) as resp:
            resp.raise_for_status()
            for line in resp.iter_lines(decode_unicode=True):
                if not line:
                    continue

                if line.startswith("data:"):
                    data = line.removeprefix("data:").strip()

            data = json.loads(data)
            results = data["data"]["search_results"]

            leandex_result = []
            for idx, result in enumerate(results):
                if idx >= num_results:
                    break
                leandex_result.append(
                    {
                        "name": result["primary_declaration"]["lean_name"],
                        "fs": result["display_statement_text"],
                        "ns": result["informal_description"],
                    }
                )
            return leandex_result
    except Exception:
        return []


def loogle(
    query: str,
    num_results: int = 10,
    sort_by_sim: bool = True,
) -> list[dict[str, str]]:
    """Search for definitions and theorems using loogle.

    Query patterns:
      - By constant: Real.sin  # finds lemmas mentioning Real.sin
      - By lemma name: "differ"  # finds lemmas with "differ" in the name
      - By subexpression: _ * (_ ^ _)  # finds lemmas with a product and power
      - Non-linear: Real.sqrt ?a * Real.sqrt ?a
      - By type shape: (?a -> ?b) -> List ?a -> List ?b
      - By conclusion: |- tsum _ = _ * tsum _
      - By conclusion w/hyps: |- _ < _ → tsum _ < tsum _

    Args:
        query (str): Search query
        num_results (int, optional): Max results. Defaults to 10.
        sort_by_sim: Whether to sort results by name similarity.

    Returns:
        List[dict] | str: Search results or error msg
    """
    try:
        req = urllib.request.Request(
            f"https://loogle.lean-lang.org/json?q={urllib.parse.quote(query)}",
            headers={"User-Agent": "lean-lsp-mcp/0.1"},
            method="GET",
        )

        with urllib.request.urlopen(req, timeout=20) as response:
            results = json.loads(response.read())

        if "hits" not in results:
            return []

        results = results["hits"]
        for result in results:
            result.pop("doc", None)

        if sort_by_sim:

            def similarity_ratio(target: str, search_name: str) -> float:
                search_name = search_name.split(".")[-1].lower()
                target = target.split(".")[-1].lower()
                return difflib.SequenceMatcher(None, target, search_name).ratio()

            sorted_results = sorted(
                results,
                key=lambda x: similarity_ratio(query, x.get("name", "")),
                reverse=True,
            )
        else:
            sorted_results = results

        loggle_result = []
        for idx, result in enumerate(sorted_results):
            if idx >= num_results:
                break
            loggle_result.append(
                {
                    "name": result["name"],
                    "fs": "theorem " + result["name"] + " " + result["type"],
                    "ns": "",
                }
            )
        return loggle_result
    except Exception:
        return []


def get_search_result(
    search_input: str,
    use_leandex: bool = True,
    use_loogle: bool = False,
    num_results: int = 5,
) -> str:
    """Return formatted theorem search results from enabled providers."""
    search_result = []
    if use_leandex:
        search_result.extend(leandex(search_input, num_results=num_results))
    if use_loogle:
        loogle_results = loogle(f'"{search_input}"', num_results=num_results)
        if len(search_result) > 0:
            searched = {res["name"] for res in search_result}
            loogle_results = [
                res for res in loogle_results if res["name"] not in searched
            ]
        search_result.extend(loogle_results)
    if not search_result:
        return ""

    search_result_str = ""

    for i, each in enumerate(search_result):
        theorem_name = each["name"]
        theorem_fs = each["fs"]
        theorem_ns = each["ns"]

        search_result_str += (
            f"Theorem {i + 1}: {theorem_name}\n\n"
            f"Formal Statement: \n```lean4\n{theorem_fs}\n```\n"
        )
        if theorem_ns and theorem_ns.strip() != "":
            search_result_str += f"Informal Description: \n{theorem_ns}\n"
        search_result_str += "\n"
    return search_result_str

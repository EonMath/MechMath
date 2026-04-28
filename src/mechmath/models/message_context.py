"""Conversation history container for multi-turn LLM prompts."""

from __future__ import annotations

from dataclasses import dataclass, field


@dataclass
class MessageContext:
    """Track system, user, and assistant messages for retry prompts."""

    system_message: str = field(default_factory=str)
    user_message: list[str] = field(default_factory=list)
    assistant_message: list[str] = field(default_factory=list)

    def add_user_message(self, message: str) -> None:
        """Append a user message to the context."""
        self.user_message.append(message)

    def add_assistant_message(self, message: str) -> None:
        """Append an assistant message to the context."""
        self.assistant_message.append(message)

    def check_last_message_role(self) -> str | None:
        """Return the role expected from the last stored message."""
        if not self.user_message and not self.assistant_message:
            return "system"
        if len(self.user_message) - len(self.assistant_message) == 1:
            return "user"
        elif len(self.assistant_message) == len(self.user_message):
            return "assistant"
        else:
            return "invalid"

    def get_messages(self, turns: int = 2, preserved: int = 1) -> list[dict[str, str]]:
        """Build an OpenAI-compatible message list from recent history."""
        messages = []
        if self.system_message:
            messages.append({"role": "system", "content": self.system_message})
        preserved = min(preserved, len(self.assistant_message))
        for idx in range(preserved):
            messages.append({"role": "user", "content": self.user_message[idx]})
            messages.append(
                {"role": "assistant", "content": self.assistant_message[idx]}
            )

        turns = min(turns, len(self.assistant_message) - preserved)
        for idx in range(turns):
            messages.append({"role": "user", "content": self.user_message[-idx - 2]})
            messages.append(
                {"role": "assistant", "content": self.assistant_message[-idx - 1]}
            )
        if self.user_message:
            messages.append({"role": "user", "content": self.user_message[-1]})
        return messages

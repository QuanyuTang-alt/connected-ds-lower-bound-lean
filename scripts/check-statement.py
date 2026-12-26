#!/usr/bin/env python3
"""Fast source checks. The Lean kernel and Comparator do the proof checking."""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def read(name: str) -> str:
    return (root / name).read_text(encoding="utf-8")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


config = json.loads(read("comparator.json"))
require(config["challenge_module"] == "Challenge", "Unexpected challenge module")
require(config["solution_module"] == "Solution", "Unexpected solution module")
require(config["theorem_names"] == ["ConnectedDS.main"], "Unexpected comparison target")
require(not config.get("definition_names"), "The challenge fixes all definitions")
require(set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
        "Unexpected axiom list")

challenge = read("Challenge.lean")
solution = read("Solution.lean")
require(len(challenge.splitlines()) <= 1000 and
        (root / "Challenge.lean").stat().st_size <= 100 * 1024,
        "Challenge exceeds Palomar's size limit")
definitions = read("ConnectedDS/Definitions.lean").rsplit("end ConnectedDS", 1)[0]
require(challenge.startswith(definitions.rstrip() + "\n"),
        "Definitions differ between the challenge and the proof")


def statement(text: str) -> str:
    require(text.count("theorem main :") == 1, "Expected a single main theorem")
    return text.split("theorem main :", 1)[1].split(":= by", 1)[0].strip()


require(statement(challenge) == statement(solution),
        "The main theorem signatures differ")
print("ConnectedDS.main has matching source statements and fixed definitions.")

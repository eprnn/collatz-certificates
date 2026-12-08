"""Check the exact theorem inventory and reject axioms outside the standard Lean set."""
from pathlib import Path
import re
import sys

EXPECTED = {
    "ClosedFRPacketAudit": [
        "ClosedFRSimulation.all_closed", "ClosedFRSimulation.normal_length",
        "ClosedFRSimulation.all_closed_champion", "ClosedFRSimulation.empty_height",
        "ClosedFR.unique_maximum", "ClosedFR.exact_maximum_formula",
        "ClosedFRPacket.raw_attainment", "ClosedFRPacket.raw_maximum",
        "Chambers.all_words", "Chambers.one_sided", "OneSidedCost.one_sided",
    ],
    "FRGlobalExact": [
        "FRGlobal.floor_sum_maximum", "FRGlobal.all_sizes", "FRGlobal.sharp",
        "FRGlobal.cap", "FRGlobal.winner_attains", "FRGlobal.only_winner",
    ],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    module, log = sys.argv[1:]
    names = []
    for line in Path(log).read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])", line)
        if not match:
            raise ValueError(f"Unrecognized axiom report for {module}: {line}")
        names.append(match.group(1))
        axioms = set(match.group(2).split(", ")) if match.group(2) else set()
        if axioms - ALLOWED:
            raise ValueError(f"Unexpected axioms for {names[-1]}: {axioms - ALLOWED}")
    if names != EXPECTED[module]:
        raise ValueError(f"Incomplete axiom report for {module}: {names}")


if __name__ == "__main__":
    main()

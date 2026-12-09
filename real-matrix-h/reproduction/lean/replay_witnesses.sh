#!/usr/bin/env bash
# Exact integer replays (Python 3 standard library) of the witnesses that are NOT in Lean: the five corner-monotone
# single-deletion witnesses, the four-state L2->Lft witness, the five-state f0->0f witness, the 66-state t2->2t
# witness (data in model_t2.json), and the 3x3 witness for the two unused rules of R_H. The three additive deletion
# witnesses and the controls of Section 8.1 are checked in Lean (HModels.lean).
set -eu
cd -- "$(dirname -- "$0")"
python3 -I -B replay_deletions5.py
python3 -I -B replay_L2_fourstate.py
python3 -I -B replay_f0_fivestate.py
python3 -I -B replay_t2_automaton.py model_t2.json 8
python3 -I -B replay_RH_unused.py

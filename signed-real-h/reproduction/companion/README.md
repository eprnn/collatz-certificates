# Companion computations

The subdirectories are independent. In lean, run bash rebuild.sh with the official Lean 4.36.0 distribution on the path. In linear-families, run python3 -I -B replay.py . with NumPy and SymPy installed. In fixed-pad, run python3 -I -B pad-orbit-exit.py and python3 -I -B pad-masked-lift.py with Matplotlib installed. Start each command in its named directory. The checked Python environment used NumPy 2.5.5, SymPy 1.14.0 and Matplotlib 3.11.2.

The Lean files cover finite digit-identification cycles and their framed soundness theorem, and the abstract counted suffix transport inequality. The linear-family calculations cover the 27 specified classes of scores. The fixed-pad checks address one 139-state example and its residue lift. The paper gives the analytic proofs and the scope of each construction.

In origin1, run python3 -I -B replay.py for the fixed-22 growth bounds using the standard library. In orbit-blocks, run python3 -I -B replay.py with SymPy to verify the two invariant blocks and their exact joint spectral radii.

In finite-controls, run python3 -I -B check.py for Controls 1, 3, 4, 5, 7 and 8. Its README lists the all-input identities and the finite ranges checked for each example.

The proofs directory contains the written arguments for Theorem 4.1 and Propositions 3.3, 4.2, 8.3 and 8.4. Its README identifies the dependent lemmas, source conventions and the separate coverage of the formal files.

CONTRIBUTIONS.md records research and verification roles for this edition. Run python3 -I -B make_paper_figures.py from the companion directory with NumPy and Matplotlib to regenerate Figures 1 and 2 in figs/.

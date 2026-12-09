# Rational certificates for the two trit-free margin systems

Run `python3 -I -B replay.py .` here with Python 3.10 or later, NumPy and SymPy. The NPZ files specify finite sets of rows and numerical search hints. The accompanying rational-weights.json gives the positive coefficients as exact fractions for hand or independent replay. Each triple lists the inequality type, positive integer input and coefficient. The checker recomputes feature vectors from binary words, finds exact rational multipliers on those rows and verifies the weighted sum in each feature coordinate. The proof uses those exact multipliers. Each family has positive weight on each of the two rewrite inequalities and zero weight on positivity constraints. A check with the second inequality removed exercises the rejection path.

The calculation concerns the 27 finite-dimensional feature families specified by the checker. The general signed-series question remains open.

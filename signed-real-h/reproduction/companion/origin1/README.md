# Mixed mean for the fixed suffix 22

Run `python3 -I -B replay.py` in this directory. The program uses Python's rational arithmetic. It checks the global rule inequalities and computes the fixed-suffix means at depths 0 through 40.

Write the score as φ(m) = (m+1)c(m). The formula in the script for c depends only on m modulo 81. After a digit of radix a and value d, the integer m becomes am+d. The indicators of the 81 residues and their products with m therefore give a nonnegative linear realization in 162 coordinates. The six carry rules preserve the integer transformations, and the three left rules agree when started at 1. In a fixed residue class of u modulo 81, each right-rule difference is affine in the period count. Checking its first value and slope suffices for every u ≥ 1.

Let Xₙ be the integer represented after n randomly chosen digits, starting at 1. Each bit has probability 1/4 and each trit probability 1/6. Then E[Xₙ₊₁] = (5/2) E[Xₙ] + 3/4. The fixed suffix 22 produces the score 8(Xₙ+1) if Xₙ modulo 9 belongs to {0,2,3,5,6}, and zero otherwise.

For n ≥ 2 the mean score is at most 8(E[Xₙ]+1). The event that the last two random digits are the zero trit has probability 1/36, independently of Xₙ₋₂. On this event Xₙ = 9Xₙ₋₂ and the mask accepts. The mean is therefore at least 8(9E[Xₙ₋₂]+1)/36. Both bounds have nth-root limit 5/2, so the exact fixed-suffix growth rate is 5/2. The finite output offers a replay of the values between those bounds.

# All eleven rules occur on each forward link

**Claim.** For left-to-right word evaluation, a nonempty well-quasi-ordered carrier cannot weakly orient all eleven rules of the Yolcu–Aaronson–Heule mixed-base system and uniformly strictly orient even one of them by an extended-monotone interpretation. In particular this covers arbitrary coupled nonlinear maps on every finite power of the naturals with componentwise weak order and strictness in the first component. The separate right-boundary argument needs only weak monotonicity of the symbols. Right-to-left evaluation and convergence of Collatz trajectories remain open in this argument.

Use the construction in INFINITE-LINKED-SET.md with first exponent at least 10 and all successive gaps at least two. The density argument allows these choices. For every selected i<j it gives a common binary suffix of length a, a positive odd run of length r=floor(2(j−i)/log₂(3/2)) ≥ 6, and a positive even run of length v=j−i. Enlarge a along its permitted progression so that a≥r+4. The binary word for the initial integer x=2^(a+i)+B begins with an implicit 1 and i zeros before the common suffix. The terminal integer y=2^(a+j)+B has the same suffix and j zeros.

## Carry normalization

In the canonical simulation, an odd shortcut first applies tR → 2R, inserting ternary carry d=2. When this carry moves left over a binary bit b, the pair b,d identifies one of the six middle rules. The new carry is floor((3b+d)/2) and the emitted binary bit is (3b+d) mod 2. At the implicit leading 1 the rule Ld rewrites to the binary representation of 3+d after its leading 1. This follows by checking 3(2u+b)+d=2(3u+floor((3b+d)/2))+((3b+d) mod 2). An even shortcut uses fR → R.

For s in {0,1,2,3,5} let X_s be the input of the (s+1)-st odd shortcut. With k=a+i−s its exact expression is

    X_s = 3^s · 2^k + e_s,     e_s = 3^s · ((B+1)/2^s) − 1.

The quotient is an integer because 2^r divides x+1 and a≥r implies 2^r divides B+1. Also 0≤e_s<3^s·2^(a−s)≤2^(k−2), since 4·3^5≤2^i. Thus the binary expansion of X_s consists of the bits of 3^s followed by a k-bit block whose first two bits are zero. Since k≥3 and X_s is odd, both zeros are still present after the terminal tR rewrite removes the last bit. Sweeping these two zeros right-to-left changes any incoming carry d in {0,1,2} first to floor(d/2) and then to zero.

Consequently the remaining sweep through the bits of 3^s, omitting the implicit leading 1, starts at carry zero regardless of all lower bits. Here f and t denote binary 0 and 1. The last column is the subsequent left-boundary rule input.

| s | 3^s in binary | Middle rule inputs, in actual sweep order above the two zeros | Left rule input |
|---|---|---|---|
| 0 | 1 | empty | L0 |
| 1 | 11 | t0 | L1 |
| 2 | 1001 | t0, f1, f0 | L0 |
| 3 | 11011 | t0, t1, f2, t1 | L2 |
| 5 | 11110011 | t0, t1, f2, f1, t0, t1, t2 | L2 |

The union contains all six middle rules and all three left rules. The trajectory contains both right rules because r,v>0. All eleven therefore occur along **one** genuine canonical derivation for each selected pair.

## Why this excludes direct rule removal

Fix any external point p. Write p_i for the value of the prefix L followed by i copies of f. The WQO gives a selected i<j with p_i≤p_j. Extend both prefixes by the common suffix followed by R. Weak monotonicity gives source≤target. Weak orientation provides the opposite comparison at every step of the actual derivation. If one rule were uniformly strict, its occurrence in the displayed derivation would still be strict under its surrounding context. This follows from preservation of strict comparisons by the outer symbol maps. Transitivity then gives the forbidden reverse weak comparison at that occurrence. It suffices that the strict comparison excludes its reverse weak comparison. No assumption of computability, affineness, or independence of coordinates enters.

For the bare fR and tR rules the marked occurrence is at the right end in left-to-right evaluation. Its outer context is empty. This gives the stronger boundary conclusion with weak symbol monotonicity alone. For the other nine rules the strict-context hypothesis is material.

A short alternative to selecting a sparse infinite clique is enough for the direct corollary. After finding p_i ≤ p_(i+d) with i≥10, monotonicity of f iterated d times gives p_i ≤ p_(i+hd) for every positive h. By irrationality of 2d/log₂(3/2), choose arbitrarily large h with the required small positive phase for v=hd. The same suffix lift and carry table apply. The actual clique is a stronger arithmetic statement and establishes a single sequence that works for every pair.

## Check status

The slope selection uses elementary real inequalities and density of irrational rotations. Each congruence, guarded orbit, bit argument and carry is specified above or in the companion note. Lean 4.36.0 checks the full direct theorem PowerCliqueResult.no_uniform_rule_LR with the slope premise discharged. Its only axioms are propext, Classical.choice and Quot.sound. PowerCliqueTrace.infinite_linked_powers_one_trace also proves that one single canonical rewrite trace contains all eleven rule types for each pair. The vector specialization formalizes Dickson’s lemma, and the weak-only boundary theorem quantifies over each fixed starting state. Run verify.sh for the clean build and literal control. Claude Opus independently reconstructed the slope, congruence, guarded orbit, isolation bound, carry scans and order argument. No global trajectory bound or uniformly strict interpretation is constructed.

## A small literal replay and an adverse control

The prefixes for 2 and 8 accept the same four-bit suffix 1001. This gives 41 and 137. The actual trajectory is

    41 → 62 → 31 → 47 → 71 → 107 → 161 → 242 → 121 → 182 → 91 → 137.

Canonical binary normalization gives 56 literal rewrite steps, with all eleven rule types represented. The standalone script replay_all_eleven.py starts from the literal rule table and checks the end word after each shortcut. This small example illustrates rule visitation and does not supply the infinite family.

The same script checks the weak-only adverse model on the two-element chain. Give the three ternary symbols constant value 1 and every other symbol constant value 0. Every rule weakly orients. All nine middle and left rules are bare strict at every argument, yet the final R sends every closed word to 0. This explains exactly where strict context preservation enters the direct theorem.

In fact the good pair implies a positive equality statement even for weak-only interpretations. The complete canonical derivation between its endpoints is weakly decreasing, and the endpoints have the opposite weak comparison. By transitivity, all its contextual values are equivalent in the preorder (equal on a partial order). It includes an occurrence of every rule. The input state may be fixed first; the selected pair can depend on that state.

# Claim-to-declaration map: Corollary 1 in Lean

Lean 4.36.0 with Mathlib at tag v4.36.0. Seven files: `Base.lean`, `Sanity.lean`, `Part1Core.lean`, `Part2Unary.lean`, `Part3Classic.lean`, `Part4TopDP.lean`, `Corollary1.lean`. Every file compiles with warnings treated as errors; no `sorry`, no `axiom`; every result depends only on `propext`, `Classical.choice`, `Quot.sound`.

## What Lean assumes and what it proves

Assumed, as explicit hypotheses of every theorem (never as `axiom`):

| Hypothesis | Lean name (`Base.lean`) | Paper | Relation |
|---|---|---|---|
| Theorem A | `CollatzT.TheoremA` | Theorem A | The same statement: every finite index type, every entrywise nonnegative family weakly orienting the eleven rules in written order, every 0 < θ < 1, every (i, j): the entries of M_L U^n (M_1 + M_2) M_R are bounded in n. |
| Strictness reduction | `CollatzT.StrictReduction` | Lemmas 2.1 and 2.2 | Weaker than the printed Lemma 2.2, hence implied by it: the drop of Φ is asked at every firing inside a word L m R (the printed lemma asks it only along the canonical derivations, whose words all have that shape), and the constants may depend on the model (the printed ones are absolute). |

Proved in Lean from those two: `CollatzT.corollary1`, the conjunction of the eleven statements below, for collatz-T and for collatz-T^rev. Lean checks the derivation of Corollary 1 from Theorem A and the strictness reduction; it does not check Theorem A or Lemmas 2.1 and 2.2, whose proofs are not formalized. The step of [THLW26, Lemma 24] that Corollary 1(2) needs (nonnegative coefficients forced by pointwise nonnegativity) is proved in `Part2Unary.lean`, not assumed.

## Definitions

| Paper | Lean | File |
|---|---|---|
| Σ = {f, t, 0, 1, 2, L, R} | `Letter` with `f t d0 d1 d2 L R` | Base |
| the eleven rules | `rules` (same order as printed) | Base |
| collatz-T^rev | `rulesRev` (both sides of each rule reversed) | Base |
| M_w in written order | `eval M w` (`eval M [] = 1`, `eval M (s :: w) = M s * eval M w`) | Base |
| nonnegative family weakly orienting a system | `WeakModel M rs` | Base |
| U = (1−θ)P + θQ | `blend M θ` | Base |
| M_L U^n (M_1 + M_2) M_R | `G M θ n` | Base |
| Φ(w) = Σ c_ij (M_w)_ij | `Phi M c w` | Base |
| words L m R, m over the five digits | `Framed w` | Base |
| written-order affine composition b_{sw} = A_s b_w + b_s | `affb A b w` with `eval A w` | Base |
| domain D (nonnegative, contains I, product-closed) | `IsDomain D` | Part1Core |
| core_δ(D) | `core D δ` | Part1Core |
| E_I, M_I, P_{I,δ}, L_{I,δ} | `EI I`, `MI I`, `PI I δ`, `LI I δ` | Part1Core |
| unary affine interpretation α(s)(x) = F_{s,0} + F_{s,1} x, composed in written order | `uapp F0 F1 w x` | Part2Unary |
| [THLW26, Theorem 18] conditions 1 to 3 for D = E_I, M_I | `UnaryWeakE`, `UnaryWeakM` | Part2Unary |
| nonnegative affine interpretation, all rules weak (left-to-right; right-to-left) | `AffWeak`; `AffWeakRL` | Part3Classic |
| nonnegative affine interpretation I_s(x) = A_s x + b_s; weak orientation of a rule list | `Part4.AffineInterpretation`, `Part4.WeakAffine` | Part4TopDP |
| top rules B and D_T^rev; usable rules D_T ∪ A and A^rev ∪ B^rev | `Part4.topRules`, `Part4.topRulesRev`, `Part4.usableRules`, `Part4.usableRulesRev` | Part4TopDP |
| essential pairs P_B and P_{T^rev}; marked root letter with its own coefficients | `Part4.essentialPairs`, `Part4.essentialPairsRev`, `Part4.MarkedInterpretation`, `Part4.markedLin`, `Part4.markedCon`, `Part4.WeakMarkedRow` | Part4TopDP |

## Corollary 1, part by part

Each statement below is a `def … : Prop` in `Corollary1.lean` over n × n matrices (`Fin n`), quantified over both systems (`IsSystem rs`: `rs = rules ∨ rs = rulesRev`). The theorems of the part files are stated over an arbitrary finite index type.

| Paper | Statement in `Corollary1.lean` | Proved from (part file) |
|---|---|---|
| 1(1), any domain D with core_δ(D) | `Cor1_1` | `cor1_1`, `cor1_1_rev` (Part1Core) |
| 1(1), E_I with P_{I,δ} | `Cor1_1_EI` | `cor1_1_EI`, `cor1_1_EI_rev` (Part1Core) |
| 1(1), M_I with L_{I,δ}, I nonempty | `Cor1_1_MI` | `cor1_1_MI`, `cor1_1_MI_rev` (Part1Core) |
| 1(2), unary, D = E_I, negative constants allowed | `Cor1_2_E` | `cor1_2_E`, `cor1_2_E_rev` (Part2Unary) |
| 1(2), unary, D = M_I, I nonempty | `Cor1_2_M` | `cor1_2_M`, `cor1_2_M_rev` (Part2Unary) |
| 1(3)(i), corner form | `Cor1_3_i` | `cor1_3_i`, `cor1_3_i_rev` (Part3Classic) |
| 1(3)(ii), affine, left-to-right | `Cor1_3_ii_LR` | `cor1_3_ii`, `cor1_3_ii_rev` (Part3Classic) |
| 1(3)(ii), affine, right-to-left | `Cor1_3_ii_RL` | `cor1_3_ii_RL`, `cor1_3_ii_RL_rev` (Part3Classic) |
| 1(3)(iii), vector form | `Cor1_3_iii` | `cor1_3_iii`, `cor1_3_iii_rev` (Part3Classic) |
| 1(4)(i), top rules, no diagonal bound | `Cor1_4_i` | `Part4.top_no_strict`, `Part4.top_rev_no_strict` (Part4TopDP) |
| 1(4)(ii), essential dependency pairs, no diagonal bound | `Cor1_4_ii` | `Part4.dp_no_strict`, `Part4.dp_rev_no_strict` (Part4TopDP) |

Differences from the printed text, all in the direction of generality: the index type may be empty (the statements are then trivial); where the paper distinguishes index 1, Lean uses an arbitrary index i; in 1(1) for E_I the index set may be empty (the strictness condition is then unsatisfiable); in 1(2) for M_I no sign condition on the constants is assumed (it is derived when I has two or more elements, and a one-element I reduces to E_I); the statements are over ℝ, which contains the integer and rational cases of 1(1), 1(3) and 1(4), whose conditions concern only the given matrices.

One restriction: the two statements of 1(2) take their conditions (the map into D, weak orientation, strictness) at every real matrix of D. For an integer or rational carrier, where the conditions are given only at matrices with entries in the carrier, the Lean hypotheses follow by a short written argument that is not formalized: every real matrix of D dominates a zero-one matrix Y of D; weak orientation at Y + m E_ab for all natural m forces nonnegative coefficient differences; monotonicity then carries the weak and the fixed-gap conditions from Y to the real matrix.

## Distinguishing instance and non-vacuity

- `Sanity.lean`: the one-dimensional all-ones model is a `WeakModel` of both systems, so the weak-orientation hypothesis can be met; a framed word exists; both systems have eleven rules.
- `Corollary1.lean`, `distinguishing_instance`: the conclusion of 1(3)(i) fails for the ten-rule system obtained by deleting tR → 2R. The one-dimensional model (bits 1, trits 2, L and R 1) weakly orients the other ten rules, has diagonal entries ≥ 1, and strictly orients L0 → Lt by 1. So the strictness condition of 1(3)(i) can be met, and the weak orientation of tR → 2R cannot be dropped. Nothing is claimed about the other ten rules taken one at a time.

## Rebuild

`./replay-all.sh` compiles the seven files in dependency order with `--trust=0 -DwarningAsError=true` and prints the axioms of every result; it ends with `REPLAY OK`.

| File | sha256 |
|---|---|
| Base.lean | 2bda4ccd5dfa935ed828409d47dd1913011c0ee972ee4c0cc8965cc41e871e30 |
| Sanity.lean | d978756d0d95a3317bc175132de2456d68047a54768e9c61f3883853f52bd066 |
| Part1Core.lean | 9efc41fcc4a4db3bfec4d0a735802356b7d6e8d4e7d8b9a7f67213d307a4e6b9 |
| Part2Unary.lean | 355737b033d4a2718ddacee4f25c1be6ddbe40f7a3b098a5d9fc99d9ffe5383e |
| Part3Classic.lean | 1e6b82b073b24129946c88b590e99d8a2aed31203c2bc7becb5586bbbf32a64a |
| Part4TopDP.lean | f5ae5e8b156af868677ff8307e2e058fe9bf9f1bca58a95a67a0c425c8d9cead |
| Corollary1.lean | a65e4ea1907b79da624ed062cabefb637ffd5da087c14c4465ee26eab4db161a |

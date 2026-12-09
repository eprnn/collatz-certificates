NOT FORMALIZED: Theorem A (it enters only as the named hypothesis `HMainBarrier`, its first paragraph word for word) and Lemma 2.1(4) (the expected firing lower bounds); Corollary 3 and the results of Sections 3-7 are outside the Lean scope (written proofs). Everything else in the Lean scope below is proved in Lean 4.

# Claim-to-declaration map

Paper: "Nonnegative Real Matrix Interpretations Remove No Rule of collatz-T-5or7mod8 or the Ten Used Rules of R_H"
(9 December 2026). Numbering checked against the release text: main.tex sha256 5dca2ad304a9be403342b6219c802936e599b8901c2aadbcfc6fc0e0cd97c5ec,
main.pdf sha256 dfec4e33ee150ccb2875c051103cad9ce8e757e9b66d82711907ed263757177c.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `--trust=0`, warnings as errors, no `sorry`,
no `axiom`, no `native_decide`. Build everything with `./build_all.sh <lean> <packages>` (the pad development in
`PADS_DIR`, default `./pads`). Each roll-up prints its axioms: propext, Classical.choice, Quot.sound only.
Names are in namespace `CollatzH` (models in `CollatzH.Models`, pads in `CollatzH.Pad`).

## Hypothesis
| Paper | Lean | File | Role |
|---|---|---|---|
| Theorem A, first paragraph (framed-word barrier for the eleven rules of H) | `HMainBarrier := Barrier rulesH` | HBase.lean | named hypothesis, not proved |
| Lemma 2.1(4) | (none) | | not formalized; written proof only |

## Outside the Lean scope
| Paper | Status |
|---|---|
| Corollary 3 (termination of every proper subsystem of H) | written proof resting on the eleven integer witnesses of Table 1 and Appendix A (replayed below and in HModels.lean) and the finite support enumeration subsystems/framed_strict.py |

## Proved from `HMainBarrier`
| Paper | Lean | File | Hypotheses |
|---|---|---|---|
| Corollary 2(1): framed-word barrier for the ten used rules of R_H | `barrier_RHu` (lift `M'_L := M_L M_t`, `weak_liftL`) | HBase.lean | `HMainBarrier` |
| Reversed systems H^rev, (R_H^u)^rev | `barrierRev_of_barrier` | HBase.lean | `Barrier rs` |
| Corollary 1(1): core interpretations, product-closed D; E_I with P_{I,δ}; M_I with L_{I,δ} | `Cor1_1`, `Cor1_1_EI`, `Cor1_1_MI` | HCorollary.lean, HPart1.lean | `HMainBarrier` |
| Corollary 1(2): unary TRS core interpretations, D in {E_I, M_I} | `Cor1_2_E`, `Cor1_2_M` | HCorollary.lean, HPart2.lean | `HMainBarrier` |
| Corollary 1(3)(i) corner form; (ii) affine LR and RL; (iii) vector form | `Cor1_3_i`, `Cor1_3_ii_LR`, `Cor1_3_ii_RL`, `Cor1_3_iii` | HCorollary.lean, HPart3.lean | `HMainBarrier` |
| Corollary 1(4)(i) top rules; (ii) essential dependency pairs; H and H^rev | `Cor1_4_i`, `Cor1_4_ii` | HCorollary.lean, HPart4.lean | `HMainBarrier` |
| Corollary 2(2): parts (1)-(4) of Corollary 1 for R_H^u and (R_H^u)^rev | `Cor1_1` ... `Cor1_3_iii` (each quantified over all four systems via `IsSystem`); `Cor1_4_i_R`, `Cor1_4_ii_R` | HCorollary.lean, HPart4R.lean | `HMainBarrier` (via `barrier_RHu`) |
| All of the above together | `corollaryH (hH : HMainBarrier)` (16 conjuncts) | HCorollary.lean | `HMainBarrier` |

## Proved directly from the stated elementary or model hypotheses (no `HMainBarrier`)
| Paper | Lean | File |
|---|---|---|
| Lemma 1.1 (monotone homogenized bridge; hypotheses: a weak affine model, diagonal entries >= 1 at the corner, a strict gap) | `bridge`, `bridge_matrix` (corner (i,i)), `bridge_offset` (corner (i,N+1)), `corner_drop` | HBridge.lean |
| Lemma 2.1(1) arithmetic (hypotheses: q >= 3, N <= q) | `Pad.h11_arithmetic` | pads/HPadArithmetic.lean |
| Lemma 2.1(2) spellings, S_{j+1} = P_q S_j, exact prefixes | `Pad.h11_spelling` | pads/HPadIdentity.lean |
| Lemma 2.1(3) literal rewriting with exact counts behind any prefix | `Pad.h11_counted` | pads/HPadH11.lean |
| Lemma 2.1(1)-(3) together | `Pad.h11` | pads/HPadH11.lean (with its supporting modules in pads/) |
| Section 8.1, control 1 (boundary cones, 2-state diagonal model) | `Models.model1_weak`, `Models.model1_growth` | HModels.lean |
| Section 8.1, control 2 (2x2 model without L1, L2; integer-conjugated form, drop 1) | `Models.model4_nine`, `Models.model4_ffR_drop`, `Models.model4_L12_violated` | HModels.lean |
| Section 8.1, control 3 (three-state residue model, empty trim, M_2 M_R = 0) | `Models.model2_weak`, `Models.model2_pad_zero` | HModels.lean |
| Section 8.1, control 4, first part (weakly monotone control I_f(y) = y + 1) | `Models.model3_weak`, `Models.model3_strict_unframed`, `Models.model3_no_drop_behind_L` | HModels.lean |
| Table 1, additive rows (delete tttR->22R, f1->0t, t0->1t) | `Models.model5`, `Models.model6`, `Models.model7` | HModels.lean |

## Exact integer scripts (NOT Lean), run by `./replay_witnesses.sh` (each exits non-zero if a check fails)
| Paper | Script |
|---|---|
| Table 1 / Appendix A, five corner-monotone witnesses (f2->1f, L0->Lt, t1->2f, ffR->0R, L1->Lff) | replay_deletions5.py |
| Table 1 / Appendix A, four-state witness for L2->Lft | replay_L2_fourstate.py |
| Table 1 / Appendix A, five-state witness for f0->0f (ffR->0R strict at (A,B) in every context) | replay_f0_fivestate.py |
| Table 1 / Appendix A, 66-state 0/1 automaton witness for t2->2t (tttR->22R drops by exactly 1 at every framed firing; bare corner difference 0) | replay_t2_automaton.py model_t2.json |
| Remark after Corollary 2 and Section 8.1 control 4: 3x3 monotone witness for the unused rules L0 -> L, Lf -> L of R_H | replay_RH_unused.py |

## Module digests (sha256, first 16 hex digits)
Corollary layer and models: HPadWords 7e79465b3d139912, HBase ab8f35060dc7af15, HPart1 1a5623229c986495,
HPart2 49b8ed04d5aaa9fd, HPart3 1faa79594b0397b5, HPart4 d9a1f172e4a1bf00, HPart4R 5d5bbbe50912c6b1,
HBridge bc00db990b5cd771, HCorollary 32ef0324af59c380, HModels 6dd55d411edb352f.
Pad development (pads/): the digests of the modules as shipped are listed in the bundle's SHA256SUMS.

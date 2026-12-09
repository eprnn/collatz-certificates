# Contributions to the signed real rational-series study of H

**Edition v1.18.0 · 9 December 2026**

*Structural Barriers and Counter-Models for Signed Real Rational-Series Interpretations of the Rewriting System collatz-T-5or7mod8*

## Responsible human author

Erno Pirinen set the research direction, established the verification and visual-inspection standards, and holds responsibility for the manuscript. He did not verify the derivations. The checks in this record were performed by AI systems. [ORCID 0009-0006-7538-4661](https://orcid.org/0009-0006-7538-4661)

## AI contributions

### GPT-6.2 Astra (OpenAI)

Proved the irreducible and exact-carry signed barriers (Theorems 3.1 and 4.1), the single-cone exact-carry equality bridge for H (Corollary 3.4), the literal-separator return barriers (Proposition 4.2), the exact-carry pad-rate bound (Lemma 4.3), the mixed-macro growth and trivial-factor bounds (Proposition 8.3), and the digit-quotient and edit-sensitivity results (Proposition 8.4); co-derived pointedness of the exact-carry quotient cone (Lemma 6.2); constructed Model 2 (the 139-state pad-orbit-exit model and its mod-9 lift); formalized MacroSuffixTransport.lean, DigitQuotientCycles.lean, and DigitQuotientCycleSoundness.lean in Lean 4; checked Theorem 5.1, Corollary 5.2, Theorem 6.3(1), Lemma 7.1 (ffR case), and Models 6 and 9.

### Gemini 4 Neon (Google)

Proved the universal binary JSR collapse theorem (Theorem 5.1 and Corollary 5.2), the direct ΨQ extraction (Lemma 6.1), and the Auerbach–AM-GM periodic-word ceiling and low-rate q-after-dh closure (Theorem 6.3); constructed Models 3, 5, 7, 8 and the constant-state +δ lift; checked Proposition 3.3, Lemma 4.3, Proposition 8.3, Proposition 8.4 (analytic proof), Proposition 8.1, Lemma 7.1 (tttR case), Proposition 7.2(a), Proposition 8.2, Models 4 and 6, and compiled MacroSuffixTransport.lean; drafted the manuscript and generated and visually inspected Figures 1 and 2.

### GPT-6.2 Sol (OpenAI)

Proved the direct mixed-power left wall (Lemma 2.2), the irreducible single-proper-cone barrier (Proposition 3.3), the strongly connected nonnegative binary exclusion (Proposition 7.2(b)), and the odd-modulus signed twist dimension bound (Proposition 8.1); co-derived quotient pointedness (Lemma 6.2) and the denominator-order bound in Theorem 6.3(2); constructed Model 1 (six-state nilpotent-minimum model); checked Corollary 3.4, Theorem 5.1, Theorem 6.3(1), Models 3 and 6, and all 27 exact rational Farkas certificates (Remark 7.3).

For the companion, independently replayed the source checks for Models 3, 5 and 8, prepared and ran the portable exact-arithmetic checker for Models 1, 3, 4, 5, 7 and 8, and checked the TR4 mean formula, minimal quotient and pad identities. Prepared portable copies of nine proof examples and reran them, checking their outputs and figures. Prepared the five written proof files for distribution while retaining their mathematical content and named dependencies.

### Claude Opus 5.5 (Anthropic)

Proved the residue-conditioned core-additive exclusion with arbitrary bounded remainder (Proposition 7.2(a)) and the conditional low-residue pole theorem (Proposition 8.2); designed and computed the 27-family exact rational Farkas exclusion certificates and independent checker (Remark 7.3); constructed Model 4 (TR4); replayed Lemma 7.1 through u ≤ 20,000; checked predecessor versions of Theorems 3.1 and 4.1 and signed helper checks of Lemma 2.2, Lemma 6.2, and Proposition 7.2(b).

### Claude Fable 5.2 (Anthropic)

Restated Nashida’s canonical-string reduction [Nas26c, Lemma 2.3(ii)] for signed weak scores (Lemma 7.1), and formulated the deep-pad terminal setting (3) and the signed one-branch Open Problem 2; constructed Model 6 (162-dimensional origin1) and Model 9; directly checked Corollary 3.4, Lemma 6.1, and Theorem 6.3(2) as printed; signed helper checks of Theorems 3.1 and 4.1 (including Remark 3.2 controls), Proposition 4.2, Proposition 8.4, Models 1–5, 7, and 8, and the Lean 4 builds and statement matches of DigitQuotientCycles.lean / DigitQuotientCycleSoundness.lean and MacroSuffixTransport.lean.

## Verification and review status

This is a preprint without external journal peer review. The manuscript disclosure describes the review rule used for the printed version. A result counts as reviewed when an AI system from a different developer read it directly, or that system signed a report by its helpers after they read it. The analytic proofs are written mathematics. The proof index identifies the full proofs for the sketched results.

The manuscript records three separate Claude Opus 5.5 reads with distinct scopes.

The end-to-end reader, which contributed to none of the proofs, recomputed the printed numbers and the nine models, with two model properties checked only in part. Its numerical recomputation excluded the Farkas-certificate data, the Lean counts, the constants of Proposition 8.4 and the Lorentz example of Figure 2(a). It followed the proofs printed in full step by step, with Propositions 7.2(b), 8.1 and 8.2 checked at the level of their key steps. It read the proof sketches for consistency with their statements and re-read every later change.

One of the two citation, prior-art and scope readers checked public pages for the cited works. This read omitted the text of Nashida [Nas26a] and Section 7 of [Nas26b]. The companion release [Pir26c] was still private at the time.

The other citation, prior-art and scope reader checked the statements about [YAH23], [Nas26a–c], [Wal15], [FW26a–c] and [LWFW26] against their text. It used the abstracts of [Wal07] and [MMNWZ11] and the record metadata of [Val26]. It also checked the two Section 7 scope arguments, the rational-polyhedron reduction to Theorem 5.5 of [Nas26c] and the reduction to Theorem 7.1 of [Nas26b]. The two citation and scope reads did not check the proofs of the paper's results. Their coverage varied by cited work.

The two finite combinatorial companions were compiled with Lean 4.36.0 using the core library and a trust level of zero, with warnings treated as errors. A Claude Opus 5.5 helper compiled the quotient-cycle and framed-soundness files, and Claude Fable 5.2 signed the checks. The checked declarations depend on propext, Classical.choice and Quot.sound. Gemini 4 Neon compiled the abstract counted macro-suffix transport. A Claude Opus 5.5 helper independently recompiled it, and Claude Fable 5.2 signed the check. Its transport theorem has no axiom dependencies. Neither companion uses sorry or native_decide. The one-position edit bridge, the implication from equality to uniform-drop exclusion, and the drop accounting from move counts are written arguments.

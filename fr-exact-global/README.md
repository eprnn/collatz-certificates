# The exact longest derivation after deleting the even right-boundary rule

Lean Assurance Lab’s 26 November 2026 paper already gives the same ternary Mersenne word at every positive payload length and follows the same sequence of odd shortcuts. It counts marked left-boundary steps and gives the widths of the digit sweeps. This package proves in Lean that the word **uniquely maximizes the total number of literal rewrites** after deleting `fR → R` from the mixed-base system of Yolcu, Aaronson and Heule. The maximum is over **all words of at most N symbols**, including missing, reversed or repeated delimiters, and over every finite choice of rewrite positions and endpoints. The uniqueness statement holds for every N ≥ 3. [Lean Assurance Lab, “The boundary trace of mixed-base Collatz conversion”, section “The cost of an all-odd rise”](https://rstation.ai/problems/collatz/papers/234) · [Yolcu, Aaronson and Heule, §4.3 and Table 1](https://d-nb.info/1304874818/34#page=28)

Yolcu, Aaronson and Heule proved that each single-rule deletion terminates on arbitrary inputs. Their archive contains a termination certificate for this particular deletion. The cost here is one unit per individual rewrite of the remaining ten rules. [Original deletion certificate](https://github.com/emreyolcu/rewriting-collatz/blob/8a4dfda60f97a6d33ff0a24fdfa7a172d4bec340/proofs/collatz-T-01.log) · [Prior-art comparison](PRIOR.md)

Termination of the full eleven-rule system and the Collatz conjecture remain open. This result gives no step toward resolving either question.

## Winner and exact height

For N ≥ 3, put m = N − 2, a = log₂ 3 and k = ⌊am⌋ + 1. In the base-three representation of 2ᵏ − 1, remove its leading digit 1 and keep all m remaining digits, including any leading zeros of this suffix. Call this word w. The **only** maximizing starting word is `LwR`. It has exactly N symbols. From it a normalizing path attains

    D(N) = Σ_{i=1}^m (k − ⌊ai⌋) + Σ_{j=0}^{k−1} (k − j + ⌈aj⌉).

Every finite rewrite path starting at a word of at most N symbols has length at most D(N). Even a path attaining that bound without any prior assumption about its endpoint must start at the specified word. At N = 0, 1, 2 the maximum is 0, 0, 1, respectively. At N = 3, 4, 5, 6 the unique winners are `L0R`, `L20R`, `L011R`, `L1201R`, with heights 6, 25, 40, 78.

The **real asymptotic coefficient** is a mathematical deduction from the checked integer formula. With C = (a + a² + a³)/2, the maximum is D(N) = C N² + O(N), where C ≈ 4.0393313206. The preparation sum is am²/2 + O(m). The odd-phase sum is (1+a)k²/2 + O(k). Substitution of k = am + O(1) and m = N − 2 gives the result. The earlier witness already yields this coefficient as a lower bound once its literal digit crossings are counted. [Earlier sweep widths](https://rstation.ai/problems/collatz/papers/234)

## What Lean checks

- **Arbitrary words, all schedules.** The module `FRGlobalExact.lean` exports `FRGlobal.floor_sum_maximum`. It gives the upper bound, a normalizing path attaining the finite sum, and the equivalence between attaining that height and being the explicit winning word. `FRGlobal.all_sizes` includes the three small caps. `FRGlobal.cap` treats every finite path, including a prefix. `FRGlobal.winner_attains` and `FRGlobal.only_winner` express attainment and uniqueness separately. Lean computes the floor and ceiling terms by exact integer binary logarithms of powers of three.
- **Cuts and small inputs.** `FRAbsorb.lean` proves that assigning the length of a second positive closed piece or a positive one-sided piece to the larger single closed input strictly beats the sum of the separate bounds. `FRTiny.lean` directly checks all words of length at most three. `FRGlobalExact.lean` uses `Chambers.classify` and `Chambers.split_path` to cover arbitrary placements of L and R. Each permanent cut partitions a path into two paths preserving its total length. The strict estimates exclude a tie from a nontrivial split or a one-sided word of length at least four. [Proof outline and asymptotic calculation](PROOF.md)
- **Closed-word cost and equality.** `ClosedFRSimulation.all_closed` gives the literal height of every `LwR` with digits from f,t,0,1,2. `ClosedFRSimulation.normal_length` gives the length of each complete schedule. `ClosedFR.unique_maximum` and `ClosedFRSimulation.all_closed_champion` identify the winning representation, including all mixed-base competitors. `ClosedFR.exact_maximum_formula` supplies the floor-log sum in `FinalCostFormula.lean`. The two `ClosedFRPacket` exports restate the result on raw symbol lists.
- **Axiom reports.** `ClosedFRPacketAudit.lean` prints eleven named reports on the closed maximum, literal semantics and chamber decomposition. `FRGlobalExact.lean` prints six on the unrestricted maximum. The verifier checks the seventeen names and each axiom list. The six global declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Full transcript](REPLAY.txt)

## Clean reproduction

Use official Lean 4.36.0, Bash, GNU sha256sum and Python 3. The packet uses the Lean distribution and its bundled Std with no additional dependencies. In the extracted directory, run

```sh
sha256sum --strict --check --quiet SHA256SUMS
bash verify.sh lean > replay.local.txt
diff -u REPLAY.txt replay.local.txt
```

A path to the Lean executable can replace `lean`. The verifier creates a fresh object directory, compiles all 47 modules in `MODULES` with `--trust=0 -DwarningAsError=true`, and runs the literal and integer controls. The 47 are 36 predecessor modules, seven modules for the closed result, its theorem-audit module, and the three global modules. All Lean sources are included.

The independent literal normalizer follows every available rewrite on every one of the 137,257 words over the seven-symbol alphabet of lengths zero through six. It compares all final words and derivation lengths reached from each starting word. It also checks the closed-word arithmetic costs on 3,906 mixed payloads of lengths zero through five. A separate integer-sum control checks all 19,531 mixed payloads of lengths zero through six and the proposed winners through payload length 200.

The comparison covers the original deletion certificate, direct-conversion papers, the named Yolcu benchmarks in TPDB and rStation paper 234. It does not cover every citing paper or anonymously renamed equivalent benchmarks.

For the full system, Nashida studied natural and arctic matrix interpretations, Kadyrbekov and Kadirbekov treated low-dimensional natural-affine interpretations with both dynamic rules strict, and Valbuena studied two-dimensional nonnegative real-affine maps with a diagonal lower bound. [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov–Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)

## Sources and contributors

The seven modules for the closed height and its formula, the three modules extending it to unrestricted words, and their shared prerequisites are included in source form. `MODULES` records the build order. The three component checksum lists identify the corresponding original source files, and `SHA256SUMS` covers the complete distribution.

Erno Pirinen directed the investigation. OpenAI GPT-6.2 Astra and OpenAI GPT-6.2 Sol developed the finite-length optimization, exact sums, passage to unrestricted literal schedules, Lean proofs and enumeration checks. Anthropic Claude Opus independently rebuilt all 47 Lean modules, reproduced the archived transcript byte for byte and checked the statement of `FRGlobal.floor_sum_maximum` for unrestricted words. Opus also computed the closed maxima through total length 12 and checked the winner’s height through payload length 35. Anthropic Claude Fable independently checked the deletion on all words through total length nine. These proofs and checks used AI systems. [Earlier formal sources and contributions](https://github.com/eprnn/collatz-certificates/tree/v1.1.0/wqo-lr)

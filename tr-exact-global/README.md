# Exact rewrite height and every maximizing word after deleting the odd right-boundary rule

Delete the single rule `tR → 2R` from the original eleven-rule mixed-base Collatz system of Yolcu, Aaronson and Heule. For every integer N ≥ 0, the maximum D(N) counts individual literal rewrites from any word of **at most N symbols**, over every finite schedule and endpoint. Put m = max(N−1, 0). Then D(N) is the sum of the binary lengths of 2·3ʲ−1 for 0 ≤ j < m. For N ≥ 3 every maximizing starting word has exactly N symbols, begins with L, and has only ternary digits after L. In particular every winner has no right marker R.

    D(N) = Σ_{j=0}^{m−1} bit_length(2·3ʲ−1) = Σ_{j=0}^{m−1} (1+⌈j log₂3⌉).

An empty sum is zero. At N = 0 the only word is empty. At N = 1 all eight words allowed by the cap have height zero. At N = 2 the maximum is one and its ten maximizing starts are exactly the left sides of the ten retained rules. For every N ≥ 1, L followed by m copies of the ternary digit 2 attains the maximum. At N = 2 through 9 the respective maxima are 1, 4, 9, 15, 23, 32, 43 and 56.

## All maximizing starting words

    T₀ = 1,     Tⱼ₊₁ = 3 max(Tⱼ, 2^⌊log₂(2·3ʲ−1)⌋).

For N ≥ 3, write m = N−1. For each integer v with Tₘ ≤ v < 2·3ᵐ, write v in base three and replace its leading 1 with L, retaining the remaining m digits including any zeros. These are precisely the maximizing words, each appearing once. Their number is **2·3ᵐ−Tₘ**. This counts starting words. D(N) counts literal rewrite steps in a schedule. Two maximizing words may have different ordered traces of left-boundary rules. At N = 3, for example, L10 and L20 both take four steps to normalize and start with different left-boundary rules.

The integer maximum, attainment, interval characterization and tie count are checked in Lean. From the ceiling sum one obtains D(N) = (log₂3/2)N² + O(N), since the combined rounding error is O(N). This real asymptotic evaluation is a mathematical deduction. Termination of the full eleven-rule system and the Collatz conjecture remain open. This deletion result gives no step toward resolving either question.

## Why the interval gives all ties

For a word starting with L and followed by digits, process its payload from left to right with the leading binary 1 implicit. Each arriving ternary digit crosses the existing explicit binary digits and is resolved at L. The total cost for that trit is the binary length of the prefix value. A binary digit joins the prefix directly. A maximizing payload is all ternary and every proper prefix has the largest possible bit length at its position. The recurrence for Tⱼ records exactly when those conditions hold. The last trit is free.

A closed word LwR can additionally use the even boundary rule once for each trailing binary zero after conversion. At length at least three, this loses against spending the right-marker position on a ternary digit. Words with no L have at most ⌊N²/4⌋ steps, and splitting a word across a nontrivial permanent cut also gives a strict loss. The labelled one-step diamond transfers the length of an explicit normalizing schedule to the upper bound for every allowed finite path, including unfinished prefixes.

At N = 3 two concrete complete schedules are `L10 → Lff0 → Lf0f → L0ff → Ltff` and `L20 → Lft0 → Lf1t → L0tt → Lttt`. Both have four literal steps. Their left-boundary labels are respectively (L1, L0) and (L2, L0).

## Prior work and contributors

Yolcu, Aaronson and Heule proved termination after each single deletion. Their archive contains a certificate for this deletion. Lean Assurance Lab’s “The boundary trace of mixed-base Collatz conversion” determines the ordered left-boundary trace for finite pure conversions and describes when distinct ternary inputs share a trace. The maximizing interval here is characterized by prefix bit lengths and may contain different traces. The literature comparison covers these sources. It does not cover every citing paper or anonymously renamed benchmark. [Yolcu–Aaronson–Heule, §4.3](https://d-nb.info/1304874818/34#page=28) · [Deletion certificate 02](https://github.com/emreyolcu/rewriting-collatz/blob/8a4dfda60f97a6d33ff0a24fdfa7a172d4bec340/proofs/collatz-T-02.log) · [Lean Assurance Lab, rStation paper 234](https://rstation.ai/problems/collatz/papers/234)

For the full system, Nashida studied natural and arctic matrix interpretations, Kadyrbekov and Kadirbekov studied one- and two-dimensional natural-affine interpretations with both dynamic rules strict, and Valbuena studied two-dimensional nonnegative real-affine maps under a diagonal lower bound. [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov–Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)

Erno Pirinen directed the investigation. OpenAI GPT-6.2 Astra and OpenAI GPT-6.2 Sol developed the conversion and boundary estimates, the unrestricted maximum, the interval enumeration and the Lean proofs and literal controls. Anthropic Claude Opus independently rebuilt all 47 Lean sources and inspected the all-size bound and the structural condition on any starting word attaining it. Opus’s statement inspection covered `TRGlobal.all_sizes` and `TRGlobal.sharp`. The interval and counting lemmas passed the kernel replay. Anthropic Claude Fable independently evaluated the formula through N = 9 and compared it with a pre-existing exhaustive deletion table. These proofs and checks used AI systems.

## Replay

The four new modules are `TRPrep`, `TRBudget`, `TRExact` and `TRWinners`. In the `TRGlobal` namespace, `all_sizes` gives the all-schedule upper bound and attainment at exact source length N. `sharp` gives a necessary shape for equality at length at least three. `winner` and `sum_formula` give the all-2 witness and the integer sum. `winners_iff`, `listed_winners`, `winners_nodup` and `winners_card` characterize, enumerate and count the ties. The 43 predecessor modules are also supplied.

With official Lean 4.36.0, Python 3, Bash and GNU sha256sum, run `bash verify.sh lean` from the extracted source directory. The verifier builds 47 modules in fresh object storage with `--trust=0 -DwarningAsError=true`, checks seven theorem axiom reports, and runs an independent literal control. The control follows every available rewrite on all 137,257 inputs through length six (228,499 distinct reachable words) and compares the complete sets of winning inputs with the interval. The source manifest and expected transcript are included.

```sh
sha256sum --strict --check --quiet SHA256SUMS
bash verify.sh lean > replay.local.txt
diff -u REPLAY.txt replay.local.txt
```

# Derivation lengths for all proper subsystems of the YAH Collatz rewrite system

Of the 2,047 proper literal subsets of the eleven rules, **1,567 have quadratic derivation length, 479 have linear derivation length, and the empty subset has height zero**. The rule test depends only on the six middle rules. Retaining **f0**, retaining **t2**, or retaining **all four of f1, f2, t0, t1** gives quadratic growth. Every other nonempty proper subset gives linear growth. Here a name such as f0 denotes the rule with that left side.

## Quantity and bounds

For a subset S of the eleven rules, let Dₛ(N) be the supremum of the numbers of sequential literal rewrites starting from any word of length at most N over the alphabet f, t, 0, 1, 2, L, R. The supremum ranges over all rewrite positions, all finite schedules, and all endpoints, including unfinished paths. The initial word may contain arbitrary repeated, absent or misplaced markers. The size N counts symbols in that word. Every proper subsystem admits a finite uniform upper bound, so its supremum is a maximum.

For every nonnegative integer N the checked estimates are as follows.

- For the empty subset, Dₛ(N) = 0.
- For each of the 479 linear subsets, ⌊N/2⌋ ≤ Dₛ(N) ≤ 104N.
- For each of the 1,567 quadratic proper subsets, ⌊N²/4⌋ ≤ Dₛ(N) ≤ 801N(N+1). The quadratic upper bound holds for every proper subset. Each quadratic lower-bound witness starts at a word of length exactly N and uses only middle rules.

The complete eleven-rule system occupies the remaining one of the 2,048 subsets and has its own `full` enumeration tag. The estimates above classify the proper subsets. Termination of the full eleven-rule system and the Collatz conjecture remain open. This result gives no step toward resolving either question.

The six middle rules are f0 → 0f, f1 → 0t, f2 → 1f, t0 → 1t, t1 → 2f, and t2 → 2t. The boundaries contribute fR → R, tR → 2R, L0 → Lt, L1 → Lff, and L2 → Lft. Yolcu, Aaronson and Heule introduced this mixed-base system and proved termination for every single deletion, which also gives termination for its subsubsystems. [Yolcu, Aaronson and Heule, §4.3](https://doi.org/10.1007/s10817-022-09658-8)

The literature comparison covers the original system, standard results on string-rewriting complexity and direct base conversion. It does not cover every citing paper or search arbitrary renamings of competition benchmarks.

For the full system, Nashida studied natural and arctic matrix interpretations, Kadyrbekov and Kadirbekov treated low-dimensional natural-affine interpretations with both dynamic rules strict, and Valbuena studied two-dimensional nonnegative real-affine maps with a diagonal lower bound. [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov–Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)

## How the proof yields the classification

**The quadratic lower witnesses.** With either commuting rule, two blocks of lengths a and b cross in ab literal steps. The other sufficient case uses the four noncommuting middle rules. Write a phase as r/5 with r in {1,2,3,4}. Reading a radix d in {2,3} emits ⌊dr/5⌋ and updates the phase numerator to dr modulo 5. Exchanging a radix 2 followed by radix 3 produces one of the four allowed rules. The two orders reach the same phase. Exchanging a binary block of length a with a ternary block of length b thus takes exactly ab steps. Choosing a = ⌊N/2⌋ and b = N−a gives ⌊N²/4⌋. One literal periodic example is fftt 0121 → 0121 fftt in 16 steps. Repeating the blocks a and b times gives 16ab steps.

**The arbitrary-word upper bound.** In an allowed step the first symbol of a redex lies in {L,f,t} and the second in {0,1,2,R}. Distinct redexes are disjoint, and the two orders preserve their labels. This gives a labelled diamond. A normalizing path with a bounded length then bounds all allowed paths from its source, including unfinished prefixes. A disabled redex is a permanent adjacent pair. The two sides of that pair can evolve independently. The proof splits arbitrary marker arrangements into one-sided intervals and intervals bracketed by L and R. In a bracketed interval a chosen preparation and a bounded canonical trajectory reach either a normal word or a disabled redex. The resulting bounds on the independent intervals give 801N(N+1). The same analysis bounds the total number of left- and right-boundary rewrites by 25N on every proper subsystem.

**The linear cases.** When both f0 and t2 are absent and one of the other four middle rules is absent, a nonnegative weight on the symbols pays for each remaining middle step. Telescoping the weights across a path gives length at most 4(N+B), where B counts its boundary rewrites. Substituting B ≤ 25N gives 104N. For any nonempty subsystem, disjoint copies of a retained two-symbol left side give ⌊N/2⌋ steps from at most N letters.

**The count.** Avoiding both single commuting mechanisms fixes f0 and t2 as absent. There are 15 proper choices among the four remaining middle rules and 32 choices among the five boundary rules, hence 480 subsets without a quadratic mechanism. One is empty. The other 1,568 subsets include the full system, leaving 1,567 quadratic proper subsets. Lean separately enumerates all canonical selections without duplicates and checks the four counts.

## Formal sources and reproduction

The root theorem file is `lean/DegreeClassification.lean`. Its `lower_quadratic`, `upper_quadratic`, `lower_linear`, `upper_linear`, `empty_trace` and `degree_counts` provide the displayed conclusions. `filter_is_enumerated` covers every literal rule selection and `enumeration_nodup` proves distinctness. `ClassificationAudit` specializes distinctness to the original table and checks the axioms of 13 declarations. The root imports 43 modules transitively. The full replay compiles these 44 sources and one audit module.

The 28 canonical-window predecessors match their frozen SHA-256 values in `PREDECESSOR-SHA256SUMS`. The sixteen subsequent classification-source digests are recorded in `CLASSIFICATION-SHA256SUMS`. `MODULES` lists the complete topological build order, and `SHA256SUMS` covers the packet's payload. Erno Pirinen directed the investigation. OpenAI GPT-6.2 Astra and OpenAI GPT-6.2 Sol developed the finite rule-language arguments, the bounds for arbitrary schedules, the middle-rule weights, the rectangular lower witnesses and their Lean proofs. Anthropic Claude Opus independently replayed the source and compared the classification with exhaustive longest paths for all 2,047 proper subsets on words through length seven. Anthropic Claude Fable independently checked the eleven single-deletion columns on words through length nine. These proofs and checks used AI systems. The earlier canonical word and trace sources are credited in the predecessor release. [Predecessor canonical definitions](https://github.com/eprnn/collatz-certificates/tree/v1.1.0/wqo-lr)

Run from the extracted directory with Lean 4.36.0, Python 3, Bash and GNU sha256sum.

```sh
sha256sum --check --quiet SHA256SUMS
bash verify.sh lean
```

The verifier creates empty object storage, sets its own LEAN_PATH, and compiles with `--trust=0 -DwarningAsError=true`. No project caches, network access or external Lean packages are required. The supplemental Python control enumerates the masks, replays mixed-radix squares and rectangles, and explores every literal schedule from all words of lengths up to four for the eleven single deletions and the four maximal linear subsystems. `REPLAY.txt` records the successful output. Prior work and comparison sources are set out in `PRIOR.md`.

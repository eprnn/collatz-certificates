# A well-quasi-order obstruction for Collatz rewriting

**This result uses left-to-right evaluation only.** On the eleven displayed mixed-base rules of Yolcu, Aaronson and Heule, the leftmost symbol acts first. In their standard interpretation convention the rightmost symbol acts first, so this is a theorem about the reversed system $T^{\mathrm{rev}}$. On a nonempty well-quasi-order, if the symbols preserve the weak and strict comparisons and all eleven rules are weakly oriented, no individual rule is strict at every input. The corresponding theorem for arbitrary such interpretations of the unreversed $T$ remains open. [Yolcu, Aaronson and Heule, Definition 2.7 and §2.2, pp. 5–6](https://d-nb.info/1304874818/34#page=5)

## The theorem

A well-quasi-order here is a reflexive, transitive relation $\le$ for which every sequence has indices $i<j$ with $p_i\le p_j$. The strict comparison $\prec$ must satisfy $a\prec b\Rightarrow b\not\le a$. Each symbol preserves both comparisons. A rule $u\to v$ is weakly oriented if $[v](p)\le[u](p)$ at every input. Direct removal of that rule would require $[v](p)\prec[u](p)$ at every input.

The proof permits arbitrary functions, including nonlinear functions that update every coordinate of $\mathbb N^d$. For every finite $d\ge1$, the Hofbauer–Waldmann specialization uses componentwise weak order, a strict first coordinate, and weak inequalities on the remaining coordinates. Under weak symbol monotonicity alone, a separate result applies to the two rules ending in R. For either chosen rule and each fixed external state, some reachable binary prefix admits a weak comparison in the reverse direction. Local strict comparisons at other inputs are possible.

## The arithmetic construction

The order argument uses the standard good-pair property. The contribution formalized here is a single infinite sequence of powers of two with this property: for every earlier and later member, appending the same binary suffix gives two endpoints of a finite, guarded shortcut Collatz trajectory. The suffix can depend on the pair. Every state exceeds one. A single canonical simulation of this trajectory uses **all eleven** literal rules. Weak monotonicity carries the good-pair comparison through the shared suffix. Any uniformly strict rule would give the incompatible comparison along that same derivation. This proves an obstruction to direct rule removal. Universal convergence remains open.

For example, appending the four bits 1001 to the binary encodings of 2 and 8 gives 41 and 137. The trajectory

    41 → 62 → 31 → 47 → 71 → 107 → 161 → 242 → 121 → 182 → 91 → 137

has eleven shortcut steps. Its canonical simulation has 56 literal rewrite steps and uses every rule. The replay also checks a two-state interpretation whose nine nonterminal rules are strictly oriented when evaluated alone but lose strictness in context. [Arithmetic proof](INFINITE-LINKED-SET.md) · [Rule coverage and scope](ALL-ELEVEN.md)

## Related results

- Yolcu, Aaronson and Heule introduced the mixed-base system and proved its termination equivalent to the Collatz conjecture. Their natural-matrix impossibility theorems 3.8 and 3.10 treat a unary encoding. The upstream letters a,b,c,d,e,f,g correspond to f,t,L,R,0,1,2 in this package. [Journal article](https://doi.org/10.1007/s10817-022-09658-8) · [Pinned eleven-rule source](https://raw.githubusercontent.com/emreyolcu/rewriting-collatz/8a4dfda60f97a6d33ff0a24fdfa7a172d4bec340/rules/collatz-T.srs)
- Hiroyuki Nashida’s revision 5, Theorem E (§9), excludes natural-matrix rule removal in every dimension for both the mixed-base system and its reversal under the stated monotonicity and comparison hypotheses. Theorem A gives an arctic-matrix barrier for both orientations. This package addresses arbitrary symbol maps on well-quasi-orders for the reversed orientation. [Nashida, revision 5, Theorems A and E](https://doi.org/10.5281/zenodo.23397105)
- Kadyrbekov and Kadirbekov study one-stage natural-affine interpretations in dimensions one and two, with both dynamic rules strict and the nine auxiliary rules weak. Valbuena treats two-dimensional nonnegative real-affine maps, including a first-coordinate offset obstruction in both orientations under a diagonal lower bound. [Kadyrbekov and Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)
- In the Chessing234 formalization, the binary digits of 3 embed in those of 5. This gives an obstruction to a simplification order decreasing on every numerical shortcut transition. Here the closed words for 41 and 137 exhibit an embedding along a derivation containing each individual rule of the eleven-rule system. [Chessing234, no_simplification_order](https://github.com/chessing234/collatz/blob/5907d2342ae461b0dbc605a4fb72bae3e29343da/Collatz/Strategy/Rewriting.lean#L198-L217)

## Reproduction and contributions

Run the following command in this directory with Lean 4.36.0 and Python 3 available. An absolute path to the Lean executable also works.

    bash verify.sh lean

The verifier compiles all 15 modules in a fresh directory, with trust zero and warnings fatal, then runs the literal rewrite example and the two-state control. The five audited public statements depend only on Lean’s standard axioms propext, Classical.choice and Quot.sound. [Verification output](PACKAGE-REPLAY.txt) · [General theorem](PowerCliqueResult.lean) · [One trace for every pair](PowerCliqueTrace.lean)

Erno Pirinen directed the investigation. The proof and formalization were developed with AI systems. Claude Fable proposed comparing binary prefixes through a common suffix and independently replayed the proof. OpenAI GPT-6.2 Astra and GPT-6.2 Sol constructed and formalized the powers-of-two family, its congruence, and the eleven-rule trace. GPT-6.2 Sol also checked the exact source independently and gave a second carry argument. Claude Opus independently reconstructed the arithmetic and the order argument. Gemini Neon checked the sparse sequence and literal rewrite examples.

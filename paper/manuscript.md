# Interpretation Barriers for Unary and Mixed-Base Collatz String Rewriting Systems

**Erno Pirinen**  
8 December 2026 · Preprint, not peer reviewed

---

## Abstract

Yolcu, Aaronson, and Heule (2021, 2023) encoded the Collatz conjecture as termination of an eleven-rule mixed-base string rewriting system $\mathcal{T}$ whose single-rule deletions all terminate, alongside unary and hybrid encodings $\mathcal{Z}, \mathcal{W}, \mathcal{L}, \mathcal{W}''$. Any extended-monotone interpretation weakly orienting such a system (or its reversal) and uniformly strictly orienting one rule removes it. Beyond affine matrices, we prove five main barriers with a public Lean 4 artifact: **(Theorem 1)** a common-context link criterion excluding rule removal on any well-quasi-order in either direction; **(Theorem 2)** its corollaries in both directions—extending [YAH23, Thm. 3.8] and its $\mathcal{Z}^{\mathrm{rev}}, \mathcal{W}$ analogues to arbitrary well-quasi-orders and nonlinear maps, and adding $\mathcal{L}$ and the five core rules of $\mathcal{W}''$; **(Theorem A1'/Corollary A1)** $\mathcal{T}^{\mathrm{rev}}$ on every preorder admitting one increasing prefix pair (hence every well-quasi-order and coupled $\mathbb{N}^d$); **(Theorem B1)** plain $\mathcal{T}$ whenever $I_f$, $I_t$, $I_f \circ I_t$, or $I_t \circ I_f$ uniformly pumps—covering every finite carrier and slice-dichotomous/polynomial maps on $\mathbb{N}^d$; and **(Theorem E)** plain $\mathcal{T}$ on $\mathbb{N} \times A$ for any total preorder $A$, without pumping. Plain $\mathcal{T}$ remains open on $\mathbb{N}^3$ and non-total well-quasi-orders without pumping. Every theorem limits proof methods and is not a Collatz result.

---

## 1. Introduction

### 1.1 Collatz Rewriting Systems, Evaluation Order, and Rule-Marker Conventions

Let $\Sigma = \{f, t, 0, 1, 2, L, R\}$ be the seven-symbol alphabet of the mixed binary–ternary Collatz string rewriting system $\mathcal{T}$ introduced by Yolcu, Aaronson, and Heule [YAH21, YAH23], where $f, t$ represent binary digits $0, 1$, the symbols $0, 1, 2$ represent ternary digits, and $L, R$ mark the left and right word boundaries (written $\triangleleft, \triangleright$ in [YAH23, §3.2]). Throughout this paper, theorem, definition, example, and section numbers for [YAH23] refer to `arXiv:2105.14697v3`. The eleven rewrite rules of $\mathcal{T}$ are:

$$
\mathcal{T} = \left\{
\begin{aligned}
  &fR \to R, && tR \to 2R, \\
  &f0 \to 0f, && f1 \to 0t, && f2 \to 1f, && t0 \to 1t, && t1 \to 2f, && t2 \to 2t, \\
  &L0 \to Lt, && L1 \to Lff, && L2 \to Lft
\end{aligned}
\right\}.
$$

Alongside $\mathcal{T}$, [YAH23] studies four unary and hybrid Collatz-type string rewriting systems:
- **Zantema's unary Collatz system $\mathcal{Z}$** ([Zan05, Thm. 16]; [YAH23, Ex. 3.1], 5 symbols $\{\textsf{h}, 1, \textsf{s}, \textsf{t}, \diamond\}$, 7 rules):
  $\textsf{h}11 \to 1\textsf{h}$, $11\textsf{h}\diamond \to 11\textsf{s}\diamond$, $1\textsf{s} \to \textsf{s}1$, $\diamond\textsf{s} \to \diamond\textsf{h}$, $\textsf{h}1\diamond \to \textsf{t}11\diamond$, $1\textsf{t} \to \textsf{t}111$, $\diamond\textsf{t} \to \diamond\textsf{h}$;
- **Zantema's partial unary system $\mathcal{W}$** ([YAH23, Ex. 3.3], 4 symbols $\{\textsf{h}, 1, \textsf{t}, \diamond\}$, 4 rules, simulating the convergent partial map $W(2m) = 3m$, $W(2m+1) = \bot$):
  $\textsf{h}11 \to 1\textsf{h}$, $1\textsf{h}\diamond \to 1\textsf{t}\diamond$, $1\textsf{t} \to \textsf{t}111$, $\diamond\textsf{t} \to \diamond\textsf{h}$;
- **Schaeffer's hybrid system $\mathcal{L}$** ([YAH23, §3.3, Thm. 3.19], 5 symbols $\{f, i, 0, L, R\}$, 7 rules):
  $fR \to R$, $fiR \to 0iiR$, $fii \to if$, $i0 \to 0iii$, $f0 \to 0f$, $Li \to Lf$, $L0 \to Lfi$;
- **The hybrid easy-map system $\mathcal{W}''$** ([YAH23, §4.1], 6 rules, simulating $W$ via $\mathcal{L}$'s auxiliary rules):
  $fR \to 0R$, $fii \to if$, $i0 \to 0iii$, $f0 \to 0f$, $Li \to Lf$, $L0 \to Lfi$, whose five **core rules** are $\mathcal{W}''_{\mathrm{core}} := \mathcal{W}'' \setminus \{Li \to Lf\}$.

Yolcu, Aaronson, and Heule [YAH21, YAH23] proved that $\mathcal{T}$ (like $\mathcal{Z}$ and $\mathcal{L}$) terminates if and only if the Collatz conjecture holds, and that deleting any single rule from $\mathcal{T}$ yields a terminating system. In [YAH23, Def. 2.14], an *extended monotone algebra* equips a carrier $A$ with symbol maps $[\sigma] \colon A \to A$ and two order relations $>$ and $\gtrsim$ such that $>$ is well-founded, $\mathord{> \cdot \gtrsim} \subseteq \mathord{>}$, and every $[\sigma]$ is monotone with respect to both $\gtrsim$ and $>$ (a *weakly monotone algebra* requires monotonicity with respect to $\gtrsim$ only). Rule removal is [YAH23, Thms. 2.6 and 2.15] (combining [Zan05, Thm. 1] with the relative-termination characterisation [EWZ08, Thm. 2]; directly [EWZ08, Thm. 3]): if an extended monotone algebra weakly orients every rule of a system $\mathcal{R}$ ($[\ell](x) \gtrsim [r](x)$) and strictly orients some rule ($[\ell](x) > [r](x)$) for all $x \in A$, that rule can be removed; for $\mathcal{T}$, since every single-rule deletion terminates, any such algebra would prove the Collatz conjecture. Our barriers assume less: a reflexive, transitive relation $\le$ and any binary relation $\prec$ satisfying $a \prec b \implies \neg(b \le a)$ (writing $a \le b$ for $b \gtrsim a$ and $a \prec b$ for $b > a$). Every extended monotone algebra satisfies this hypothesis: if both $b > a$ and $a \gtrsim b$ held, compatibility $\mathord{> \cdot \gtrsim} \subseteq \mathord{>}$ would yield $b > b$, which well-foundedness of $>$ excludes. By contrast, weak monotonicity alone suffices only for *relative top termination*—termination restricted to rewrite steps applied at the outermost (root) position of a string, where strictness need not be preserved under surrounding contexts (Section 5.1, Item 4).

**Evaluation and rule-marker convention.** In [YAH23, §2.2] and Nashida [Nas26, Def. 9.1], a symbol interpretation $I \colon \Sigma \to (X \to X)$ extends to strings $w = s_1 s_2 \cdots s_n \in \Sigma^*$ by right-to-left function composition:

$$
\llbracket s_1 s_2 \cdots s_n \rrbracket_{\mathrm{RL}}(x) := \big(I_{s_1} \circ I_{s_2} \circ \cdots \circ I_{s_n}\big)(x),
$$

so the **rightmost** symbol acts first. Left-to-right composition

$$
\llbracket s_1 s_2 \cdots s_n \rrbracket_{\mathrm{LR}}(x) := \big(I_{s_n} \circ \cdots \circ I_{s_2} \circ I_{s_1}\big)(x)
$$

applies the **leftmost** symbol first. Reversing every string in a system $\mathcal{R}$ turns right-to-left evaluation of the reversed system $\mathcal{R}^{\mathrm{rev}} = \{\ell^{\mathrm{rev}} \to r^{\mathrm{rev}} \mid (\ell \to r) \in \mathcal{R}\}$ into left-to-right evaluation of $\mathcal{R}$ (and vice versa). For $\mathcal{T}$, because reversing strings swaps the left and right ends of a word—for instance, $fR \to R$ of $\mathcal{T}$ reverses to $Rf \to R$ at the left end of $\mathcal{T}^{\mathrm{rev}}$—we name boundary rules strictly by marker:
- the **two $R$-rules**: $fR \to R$ and $tR \to 2R$;
- the **three $L$-rules**: $L0 \to Lt$, $L1 \to Lff$, and $L2 \to Lft$;
- the **six internal digit rules**: $f0 \to 0f$, $f1 \to 0t$, $f2 \to 1f$, $t0 \to 1t$, $t1 \to 2f$, and $t2 \to 2t$.

Consistent with this equivalence, results for $\mathcal{T}^{\mathrm{rev}}$ use left-to-right composition (`eval` / `evalLR`) on the rules of $\mathcal{T}$ displayed above, and results for $\mathcal{T}$ use right-to-left composition (`evalRL`); Theorems 1 and 2 are stated parametrically in the evaluation direction $d \in \{\mathrm{LR}, \mathrm{RL}\}$.

**Reversal equivalence and scope of the five main results.** Because a string rewriting system $\mathcal{R}$ terminates if and only if its reversal $\mathcal{R}^{\mathrm{rev}}$ terminates ([YAH23, Lem. 2.8]; [Zan05, Lem. 2]), a termination proof could target either orientation. This paper proves five main barriers:
- **Theorem 1** establishes a general **common-context link criterion** for any string rewriting system in **either** evaluation direction on any nonempty well-quasi-order: if a sequence of core words $(a_n)$ has the property that every infinite subfamily contains $i < j$ and a common exterior word $s$ with a derivation using rule $r$ from $a_i s$ to $a_j s$ (in $\mathrm{LR}$) or $s a_i$ to $s a_j$ (in $\mathrm{RL}$), then no extended-monotone interpretation removes $r$;
- **Theorem 2** derives complete well-quasi-order barriers in **both** evaluation directions for Zantema's $\mathcal{Z}$ (all 7 rules), Zantema's $\mathcal{W}$ (all 4 rules), Schaeffer's $\mathcal{L}$ (all 7 rules), and the five core rules of $\mathcal{W}''$ as corollaries via additive splitting of a one-letter tally—extending [YAH23, Thm. 3.8] and its $\mathcal{Z}^{\mathrm{rev}}, \mathcal{W}$ analogues from natural matrix interpretations to arbitrary well-quasi-orders and arbitrary coupled monotone maps, and adding $\mathcal{L}$ and $\mathcal{W}''_{\mathrm{core}}$;
- **Theorem A1'** (with Corollaries A1 and A2) instantiates Theorem 1 for $\mathcal{T}^{\mathrm{rev}}$ via the arithmetic linking engine of Lemma 3.2—and sharpens it to any preordered carrier admitting a single increasing prefix pair $\llbracket L f^i \rrbracket_{\mathrm{LR}}(p) \le \llbracket L f^j \rrbracket_{\mathrm{LR}}(p)$ ($i < j$), covering every nonempty well-quasi-order and arbitrary coupled maps on $\mathbb{N}^d$ under the first-coordinate-strict order of [EWZ08];
- **Theorem B1** (with Theorems B2 and B3) excludes extended-monotone rule removal for plain $\mathcal{T}$ on any nonempty preordered carrier whenever **any one** of the four maps $I_f$, $I_t$, $I_f \circ I_t$, or $I_t \circ I_f$ uniformly pumps ($F^K \le F^{K+T}$ for some $K \in \mathbb{N}$ and $T > 0$)—covering every finite nonempty preorder and, on $\mathbb{N}^d$, every coordinatewise monotone map satisfying a unary slice dichotomy (including all natural-valued integer- or real-coefficient polynomial maps on $\mathbb{N}^d$), with the remaining symbol maps arbitrary;
- **Theorem E** excludes extended-monotone rule removal for plain $\mathcal{T}$ on $\mathbb{N} \times A$ for any nonempty total preorder $A$ (for instance $A = \mathbb{N}$, giving $\mathbb{N}^2$, or $A = \mathbb{R}$) under arbitrary coupled interpretations with **no** pumping hypothesis.

What remains open is plain $\mathcal{T}$ beyond Theorems B1 and E: already on $\mathbb{N}^3$ (and on $\mathbb{N}^d$ for $d \ge 3$ or general non-total well-quasi-orders) without a pumping assumption.

### 1.2 Relation to Prior Work and Classical Context

**Classical context.** A simplification ordering in the sense of Dershowitz [Der82, Def. 2] contains the homeomorphic embedding: if $s$ is embedded in $t$, then $s \preceq t$ ([Der82], Embedding Lemma). So a derivation $t \to^+ s$ in which $t$ embeds in $s$ rules out every termination proof by a simplification ordering ([Der82], First Termination Theorem; see also [Der87, Thm. 8]). For $\mathcal{T}$ such a derivation is immediate: $LtR \to L2R \to LftR$, and $LtR$ embeds in $LftR$. Ferreira and Zantema call a system totally terminating if it is normalised by a well-founded monotone algebra whose order is total [FZ96; report RUU-CS-92-42, Def. 2.2], and observe that every totally terminating system admits a simplification order; hence $\mathcal{T}$ is not totally terminating either. Theorems 1 and A1' go in a different direction: their carriers need neither totality nor the subterm property, and the conclusion is the rule-removal form.

**Recent Collatz-rewriting barriers.** In [YAH23, Thm. 3.8], Yolcu, Aaronson, and Heule proved via Berstel's theorem on $\mathbb{N}$-rational sequences that natural matrix interpretations of any dimension remove no rule of Zantema's unary system $\mathcal{Z}$ (with analogues for $\mathcal{Z}^{\mathrm{rev}}$, $\mathcal{W}$, and dependency pairs in [YAH23, Thm. 3.10]—for the latter, [Nas26, §13.2] records counterexamples unless weak orientation of the remaining dependency pairs is also required), and remarked in [YAH23, §6]: *"Although matrix interpretations lead to automated proofs of several weakened variants discussed in this paper, it might still be the case that there exist no such interpretations to establish the termination of the Collatz system $\mathcal{T}$ (as we have shown in the case of natural matrix interpretations for Zantema's system $\mathcal{Z}$). This would be an interesting result in itself."* Subsequent work established linear and affine barriers for $\mathcal{T}$ and $\mathcal{T}^{\mathrm{rev}}$:
- **Nearest prior result for $\mathcal{T}$ — Nashida [Nas26, rev. 5]:** Proved in arbitrary dimension $D \ge 1$ (with Lean 4 formalisation) that natural-number matrix interpretations [HW06, EWZ08] in both the first-coordinate-strict form of [EWZ08] and the corner-comparing form of [HW06] ([Nas26, Thm. E / Thm. 9.2(i)]: *"If $J$ is monotone and weakly orients all 11 rules of $\mathcal{T}$, it strictly orients none of them. The same holds for $\mathcal{T}^{\mathrm{rev}}$"*) and arctic matrix interpretations over $\mathbb{A}_{\mathbb{N}}$ ([Nas26, Thm. A]) remove no rule of $\mathcal{T}$ or $\mathcal{T}^{\mathrm{rev}}$. In addition, [Nas26, Thm. 9.2(ii)] proves that weakly monotone natural-number matrix interpretations strictly orient none of the three $L$-rules of $\mathcal{T}$ and neither $R$-rule of $\mathcal{T}^{\mathrm{rev}}$, [Nas26, Prop. 9.4(ii)] exhibits dimension-one weakly monotone affine interpretations strictly orienting all eight non-$L$ rules of $\mathcal{T}$ and all nine non-$R$ rules of $\mathcal{T}^{\mathrm{rev}}$, and [Nas26, Thm. 9.2(iii)] addresses dependency pairs. In *"What we do not show"* [Nas26, p. 5], Nashida explicitly lists lexicographic vector comparisons, core matrix interpretations on domain MI, and rational, real, and polynomial interpretations as outside the scope of that work.
- **Low-dimensional affine barriers:** Kadyrbekov and Kadirbekov [KK26, Thms. 4.1 and 5.11] proved via Farkas certificates and zero-pattern classification that no one-stage natural affine interpretation in dimensions $1$ or $2$ strictly orients both dynamic rules while weakly orienting the nine base-conversion rules. Valbuena [Val26, Thms. 1 and 2] established first-offset obstructions for nonnegative real affine interpretations in two coordinates (both $\mathcal{T}$ and $\mathcal{T}^{\mathrm{rev}}$ under $(M_s)_{00} \ge 1$, and a reversed top obstruction for the two reversed dynamic rules without diagonal bounds).
- **Simplification-order obstruction on shortcut steps:** The `Chessing234` formalisation [Che26] used the two-step binary digit embedding of $3$ into $5$ to exclude simplification orders decreasing on every numerical shortcut transition of the accelerated map; Table 1 in Section 4 includes a single-derivation certificate (`OpusSimplificationCertificate.lean`) applying the same embedding idea (`41` $\to^{56}$ `137`) to rule removal on the eleven literal rules of $\mathcal{T}$.

Our five main theorems advance beyond linear and affine matrix interpretations in exact, scoped ways:
- **Theorems 1 and 2** introduce a single well-quasi-order common-context criterion covering both evaluation directions, extending [YAH23, Thm. 3.8] and its $\mathcal{Z}^{\mathrm{rev}}, \mathcal{W}$ analogues from natural matrix interpretations to arbitrary well-quasi-orders and arbitrary coupled nonlinear monotone maps while adding $\mathcal{L}$ and the five core rules of $\mathcal{W}''$—and explaining why the common-context mechanism succeeds in both directions on unary systems and in left-to-right on $\mathcal{T}^{\mathrm{rev}}$, yet stops on plain $\mathcal{T}$.
- **Theorem A1' (with Corollaries A1 and A2)** generalises the $\mathcal{T}^{\mathrm{rev}}$ half of [Nas26, Thm. 9.2(i)] from affine maps on $\mathbb{N}^D$ to **arbitrary extended-monotone maps on any preordered carrier admitting one increasing prefix pair**—hence every nonempty well-quasi-order, including arbitrary nonlinear coupled interpretations on $\mathbb{N}^d$ under the order of [EWZ08].
- **Theorem B1 (with Theorems B2 and B3)** advances the plain-$\mathcal{T}$ half beyond affine matrices to arbitrary-degree nonlinear interpretations on $\mathbb{N}^d$ whenever $I_f$, $I_t$, $I_f \circ I_t$, or $I_t \circ I_f$ uniformly pumps—covering all natural-valued integer-coefficient and real-coefficient multivariate polynomial maps on $\mathbb{N}^d$ (addressing the polynomial/real-coefficient boundary on natural grids listed in [Nas26, p. 5]), while all remaining symbol maps are arbitrary extended-monotone maps.
- **Theorem E** excludes extended-monotone rule removal for all coupled two-coordinate interpretations on $\mathbb{N} \times A$ for any nonempty total preorder $A$ (for example $A = \mathbb{N}$, giving $\mathbb{N}^2$, or $A = \mathbb{R}$) for plain $\mathcal{T}$ without any polynomial or pumping hypothesis.

Section 4 tabulates five additional formalised results and controls for $\mathcal{T}$ and $\mathcal{T}^{\mathrm{rev}}$ in the public artifact (weak top termination on well-quasi-orders, a two-derivation pointwise barrier, the simplification-order rule-removal certificate, total-preorder weak-monotonicity classification with sharpness witnesses complementing [Nas26, Prop. 9.4(ii)], and total well-order collapse). Modulo-8 Collatz variants and separate structural analyses of rule-avoiding gaps and derivation bounds for single-rule deletions lie outside the scope of this paper.

---

## 2. Main Theorems

Every formalised statement below matches the hypotheses and conclusions of its Lean 4 declaration (where explicit witness formulas from a proof or a paper corollary are printed alongside an export, this is stated explicitly; Appendix A records the public repository tags, URLs, declarations, and SHA-256 digests).

### 2.1 Theorems 1 and 2: Common-Context Link Criterion and Unary/Hybrid Corollaries

**Definition 2.1 (Well-quasi-order and exterior context).** A *well-quasi-order* (`PowerCliqueWQO.WQO`, `UnaryBarrier.Good`) on a set $X$ is a reflexive, transitive relation $\le$ such that every infinite sequence $x \colon \mathbb{N} \to X$ contains a *good pair*: indices $i < j$ with $x_i \le x_j$ [Dic13, Hig52]. For an alphabet $S$, evaluation direction $d \in \{\mathrm{LR}, \mathrm{RL}\}$, core word $a \in S^*$, and exterior word $s \in S^*$, define the *exterior wrapping* (`UnaryBarrier.exterior`):

$$
\mathrm{ext}_{\mathrm{LR}}(a, s) := a s, \qquad \mathrm{ext}_{\mathrm{RL}}(a, s) := s a.
$$

Thus in both directions, the core word $a$ is evaluated **first** (innermost) and the exterior word $s$ is evaluated **second** (outermost): $\llbracket \mathrm{ext}_d(a, s) \rrbracket_d(x) = \llbracket s \rrbracket_d(\llbracket a \rrbracket_d(x))$.

**Theorem 1 (Common-context link criterion, both directions; `UnaryBarrier.subfamily_criterion`, `UnarySubfamily.increasingSubsequence`, `UnarySubfamily.goodEdge`).**
*Let $\mathcal{R}$ be any finite string rewriting system (a finite list of rules, as in the Lean statement; the written proof does not use finiteness) over an alphabet $S$, let $d \in \{\mathrm{LR}, \mathrm{RL}\}$ be either evaluation direction, and let $(X, \le)$ be any nonempty well-quasi-order equipped with any binary relation $\prec$ incompatible with reversed $\le$ ($a \prec b \implies \neg(b \le a)$). Let $I \colon S \to (X \to X)$ preserve both $\le$ and $\prec$ and weakly orient every rule of $\mathcal{R}$ under $\llbracket \cdot \rrbracket_d$ (`UnaryBarrier.Model`). Fix a rule $r = (\ell \to r') \in \mathcal{R}$ and a sequence of core words $a \colon \mathbb{N} \to S^*$. Suppose that **every infinite subfamily** hits a common-context $r$-link (`UnarySubfamily.HitsEverySubfamily`): for every strictly increasing $f \colon \mathbb{N} \to \mathbb{N}$, there exist $i < j$ and a common exterior word $s \in S^*$ such that there is a finite $\mathcal{R}$-derivation from $\mathrm{ext}_d(a_{f(i)}, s)$ to $\mathrm{ext}_d(a_{f(j)}, s)$ using the rule $r$ at least once (`MatrixBarriers.RewWith`). Then $r$ is **not** uniformly strict on $X$:*

$$
\neg\Big(\forall x \in X,\; \llbracket r' \rrbracket_d(x) \prec \llbracket \ell \rrbracket_d(x)\Big).
$$

Note that the exterior word $s$ may depend on the linked pair $(f(i), f(j))$, and the order axioms are again minimal ($\prec$ need not be transitive or well-founded; irreflexivity follows from reflexivity of $\le$ and incompatibility).

**Theorem 2 (Four unary and hybrid Collatz systems as corollaries, both directions; `UnaryBarrier.no_unary`, `UnaryBarrier.zantema_all`, `EasyUnary.noStrictRule`, `UnaryBarrier.schaeffer_all`, `UnaryBarrier.hybrid_core`).**
*Let $(X, \le)$ be any nonempty well-quasi-order with any compatible strict relation $\prec$ ($a \prec b \implies \neg(b \le a)$), and let $d \in \{\mathrm{LR}, \mathrm{RL}\}$ be **either** evaluation direction. Then no extended-monotone interpretation $I$ removes:*
1. *any of the **7 rules** of Zantema's unary Collatz system $\mathcal{Z}$ ([YAH23, Ex. 3.1]; `UnaryBarrier.zantema_all`);*
2. *any of the **4 rules** of Zantema's partial unary system $\mathcal{W}$ ([YAH23, Ex. 3.3]; `EasyUnary.noStrictRule`);*
3. *any of the **7 rules** of Schaeffer's hybrid system $\mathcal{L}$ ([YAH23, §3.3, Thm. 3.19]; `UnaryBarrier.schaeffer_all`);*
4. *any of the **5 core rules** $\mathcal{W}''_{\mathrm{core}} = \mathcal{W}'' \setminus \{Li \to Lf\}$ of the hybrid easy-map system $\mathcal{W}''$ ([YAH23, §4.1]; `UnaryBarrier.hybrid_core`), when all **6 rules** of $\mathcal{W}''$ are weakly oriented.*

*Relation to [YAH23, Theorem 3.8]:* Yolcu, Aaronson, and Heule [YAH23, Thm. 3.8] proved that no natural matrix interpretation of any dimension directly removes any rule of Zantema's $\mathcal{Z}$, using Berstel's theorem on $\mathbb{N}$-rational sequences and the three-step shortcut chain $\diamond\textsf{h}1^{8m+1}\diamond \to_{\mathcal{Z}}^* \diamond\textsf{h}1^{9m+2}\diamond$ ($8m+1 \mapsto 12m+2 \mapsto 6m+1 \mapsto 9m+2$); their remark after [YAH23, Thm. 3.10] already gives the analogues for the reversed system $\mathcal{Z}^{\mathrm{rev}}$ and states that natural matrix interpretations fail to prove termination of $\mathcal{W}$. Theorem 2 uses the same all-rule chain for $\mathcal{Z}$ (together with $2m \mapsto 3m$ for $\mathcal{W}$, $64m+58 \mapsto 81m+75$ for $\mathcal{L}$, and $2m \mapsto 3m+3$ for $\mathcal{W}''$), extends [YAH23, Thm. 3.8] and those analogues from natural matrix interpretations to arbitrary well-quasi-ordered carriers and arbitrary monotone maps—because $\mathbb{N}^d$ with the componentwise order is a well-quasi-order (Dickson's lemma [Dic13]) and the interpretations of [YAH23, Thm. 3.8] are extended-monotone maps on it—and adds $\mathcal{L}$ and the five core rules of $\mathcal{W}''$, with no matrix representation or $\mathbb{N}$-rationality hypothesis. (Dependency-pair top termination as in [YAH23, Thm. 3.10]—where [Nas26, §13.2] records counterexamples unless weak orientation of the remaining dependency pairs is also required—and the sixth rule $Li \to Lf$ of $\mathcal{W}''$ lie outside Theorem 2.)

### 2.2 Theorem A1' and Corollaries A1, A2: Extended-Monotone Interpretations of $\mathcal{T}^{\mathrm{rev}}$

For the mixed-base system $\mathcal{T}^{\mathrm{rev}}$ (left-to-right evaluation of $\mathcal{T}$), the arithmetic linking engine of Lemma 3.2 supplies the links required by Theorem 1 across a sparse infinite clique of power-of-two prefixes $a_k = L f^{e(k)}$ (`PowerCliqueTrace.infinite_linked_powers_one_trace`), making the well-quasi-order barrier (Corollary A1) an immediate mixed-base instance of Theorem 1. Because the binary-zero map $I_f$ acts iteratively on prefixes $L f^n$, the one-pair amplification argument sharpens this instance further to **Theorem A1'**, which drops the well-quasi-order hypothesis altogether:

**Theorem A1' (One-pair barrier and reachable-state antichain theorem for $\mathcal{T}^{\mathrm{rev}}$; `OnePair.no_strict_reachable`, `OnePair.no_uniform_rule_LR`, `OnePair.prefix_antichain_of_fR`).**
*Let $X$ be any type equipped with a reflexive, transitive relation $\le$ (**no** well-quasi-order assumption) and any binary relation $\prec$ incompatible with reversed $\le$ ($a \prec b \implies \neg(b \le a)$). Let $I \colon \Sigma \to (X \to X)$ satisfy:*
1. *(Weak monotonicity)* $\forall s \in \Sigma,\; \forall a, b \in X,\; a \le b \implies I_s(a) \le I_s(b)$;
2. *(Strict monotonicity)* $\forall s \in \Sigma,\; \forall a, b \in X,\; a \prec b \implies I_s(a) \prec I_s(b)$;
3. *(Weak orientation of $\mathcal{T}^{\mathrm{rev}}$)* $\forall (\ell \to r) \in \mathcal{T},\; \forall x \in X,\; \llbracket r \rrbracket_{\mathrm{LR}}(x) \le \llbracket \ell \rrbracket_{\mathrm{LR}}(x)$.

*Then:*
- *(One-pair reachable barrier):* If there exist a single point $p \in X$ and indices $i < j$ ($i = 0$ allowed) with $\llbracket L f^i \rrbracket_{\mathrm{LR}}(p) \le \llbracket L f^j \rrbracket_{\mathrm{LR}}(p)$, then no rule $(\ell \to r) \in \mathcal{T}$ is strict across all word-reachable states from $p$ ($\neg\forall u \in \Sigma^*,\; \llbracket r \rrbracket_{\mathrm{LR}}(\llbracket u \rrbracket_{\mathrm{LR}}(p)) \prec \llbracket \ell \rrbracket_{\mathrm{LR}}(\llbracket u \rrbracket_{\mathrm{LR}}(p))$); in particular, no rule is uniformly strict on $X$.
- *(Antichain necessary condition):* Moreover, if the $R$-rule $fR \to R$ is strict at every state reachable from $p$ ($\forall u \in \Sigma^*,\; I_R(\llbracket u \rrbracket_{\mathrm{LR}}(p)) \prec I_R(I_f(\llbracket u \rrbracket_{\mathrm{LR}}(p)))$), then the prefix orbit $p_n := \llbracket L f^n \rrbracket_{\mathrm{LR}}(p)$ is an **antichain in both directions**: for all $i < j$, both $p_i \not\le p_j$ and $p_j \not\le p_i$.

**Corollary A1 (All-eleven direct WQO barrier for $\mathcal{T}^{\mathrm{rev}}$ as an instance of Theorem 1; `PowerCliqueResult.no_uniform_rule_LR`).**
*Let $(\alpha, \le)$ be any nonempty well-quasi-order and let $I \colon \Sigma \to (\alpha \to \alpha)$ satisfy (1)–(3) above for any relation $\prec$ incompatible with reversed $\le$. Then no rule $(\ell \to r) \in \mathcal{T}$ is uniformly strict: for every $(\ell \to r) \in \mathcal{T}$,*
$$
\neg\Big(\forall p \in \alpha,\; \llbracket r \rrbracket_{\mathrm{LR}}(p) \prec \llbracket \ell \rrbracket_{\mathrm{LR}}(p)\Big).
$$

**Corollary A2 (Finite-dimensional nonlinear coupled vector interpretations; `PowerCliqueHW.no_uniform_rule_HW_LR`).**
*For every $d \ge 0$, equip $\mathbb{N}^{d+1}$ with componentwise weak order $a \le b \iff \forall c,\; a_c \le b_c$ and the strict order of [EWZ08] (`firstLT`, named `HW` in the Lean artifact for historical reasons): $a \prec b \iff a_0 < b_0 \land \forall c \ge 1,\; a_c \le b_c$ (strict in the first component, weak in the others). If $I \colon \Sigma \to (\mathbb{N}^{d+1} \to \mathbb{N}^{d+1})$ preserves both $\le$ and $\prec$ and weakly orients all eleven rules of $\mathcal{T}^{\mathrm{rev}}$, then no rule is uniformly strict with respect to $\prec$. Each symbol map $I_s$ may be nonlinear and coupled (each output coordinate may depend arbitrarily on all $d+1$ input coordinates).*

### 2.3 Theorems B1, B2, and B3: Extended-Monotone Interpretations of Plain $\mathcal{T}$ via Pumping, Slices, and Polynomials

**Theorem B1 (Abstract uniform-pumping barriers for $\mathcal{T}$: $I_f$, $I_t$, $I_f \circ I_t$, and $I_t \circ I_f$; `RLPumpBridge.no_uniform_rule`, `SolTPumpBridge.no_uniform_rule`, `SolMixedComparison.no_uniform_rule`).**
*Let $X$ be a nonempty set equipped with a reflexive, transitive relation $\le$ (**no** well-quasi-order assumption) and any compatible relation $\prec$ ($a \prec b \implies \neg(b \le a)$). Let $I \colon \Sigma \to (X \to X)$ preserve both $\le$ and $\prec$ and weakly orient all eleven rules of $\mathcal{T}$ under right-to-left composition ($\forall (\ell \to r) \in \mathcal{T},\; \forall x \in X,\; \llbracket r \rrbracket_{\mathrm{RL}}(x) \le \llbracket \ell \rrbracket_{\mathrm{RL}}(x)$). Suppose there exist $K \in \mathbb{N}$ and $T > 0$ such that*
$$
\forall x \in X,\qquad F^K(x) \le F^{K+T}(x)
$$
*for **at least one** of the four maps*
$$
F \in \big\{\, I_f,\;\; I_t,\;\; I_f \circ I_t,\;\; I_t \circ I_f \,\big\}
$$
*(the binary-zero map `RLPumpBridge`, the binary-one map `SolTPumpBridge`, or either alternating two-letter composite `SolMixedComparison` with Boolean parameter `false` for $I_f \circ I_t$ and `true` for $I_t \circ I_f$). Then no rule $(\ell \to r) \in \mathcal{T}$ is uniformly strict under right-to-left composition.*

*Remark 2.2 (Finite carriers and bounded $I_t$-contraction).* Theorem B1 immediately covers every **finite** nonempty preordered carrier $X$: the iterates $I_f^n$ lie in the finite self-map space $X^X$, so by the pigeonhole principle there exist $K \in \mathbb{N}$ and $T > 0$ with $K + T \le |X|^{|X|}$ such that $I_f^K = I_f^{K+T}$, whence $I_f^K(x) \le I_f^{K+T}(x)$ holds uniformly by reflexivity of $\le$. Likewise, every finite preorder is a well-quasi-order (any sequence in $X$ repeats a value, giving $i < j$ with $x_i = x_j \le x_j$), so Corollary A1 covers $\mathcal{T}^{\mathrm{rev}}$. Thus no finite extended-monotone algebra removes any rule in either direction (direct paper deduction from Corollary A1 and Theorem B1). As a further kernel-checked specialization of the $I_t$ branch of Theorem B1 (`SolTFiniteContraction.no_uniform_rule`), on $\mathbb{N} \times A \times \mathbb{N}$ under componentwise $\le$ and first-coordinate-strict $\prec$, if $I_t$ inflates the middle $A$-coordinate, maps the last coordinate into a bounded range $[0, B]$, and strictly decreases every positive last coordinate, then $I_t^{B+1}(p) \le I_t^{B+2}(p)$ holds uniformly and no rule is uniformly strict.

**Theorem B2 (Uniform pumping from slice dichotomy and dimension-uniform polynomial bounds; `UniformSliceThreshold.uniform_pump`, `CutCells.uniform_pump`, `RLPumpResult.dimension_uniform`).**
*Let $d \in \mathbb{N}$ and equip $\mathbb{N}^d$ with componentwise $\le$.*
1. *(Slice-dichotomy uniform pumping):* Call a map $F \colon \mathbb{N}^d \to \mathbb{N}^d$ *slice-dichotomous* (`UniformSliceThreshold.SliceDichotomy F`) if for every basepoint $x \in \mathbb{N}^d$ and every pair of coordinates $i, j \in \{0, \dots, d-1\}$, the unary coordinate slice $t \mapsto F(x[i := t])_j$ is either constant on $\mathbb{N}$ or eventually at least the identity ($\exists C \in \mathbb{N},\; \forall t \ge C,\; t \le F(x[i := t])_j$). Every coordinatewise monotone, slice-dichotomous map $F \colon \mathbb{N}^d \to \mathbb{N}^d$ admits a uniform cutoff $C \in \mathbb{N}$ satisfying `CutCells.Drop C F` (defined in Section 3.5) and constants $K \in \mathbb{N}, T > 0$ such that $\forall x \in \mathbb{N}^d,\; \forall j,\; F^K(x)_j \le F^{K+T}(x)_j$.
2. *(Dimension-uniform constants for nonnegative-integer polynomials):* For every dimension $d \in \mathbb{N}$, there exist $K \in \mathbb{N}$ and $T > 0$ depending **only on $d$** such that every polynomial map $F \colon \mathbb{N}^d \to \mathbb{N}^d$ built from nonnegative integer constants, variables, $+$, and $\times$ (`PolyFaces.PMap d`) satisfies $\forall x \in \mathbb{N}^d,\; \forall j,\; F^K(x)_j \le F^{K+T}(x)_j$. The Lean export `RLPumpResult.dimension_uniform` states this existentially; its proof instantiates the explicit witnesses
   $$
   K = 2^d + d \cdot (2^d)!, \qquad T = d! \cdot (2^d)!
   $$
   (using $N = 2^d$, $P = \mathrm{period}(N)$, $K = N + dP$, and $T = \mathrm{period}(d)\cdot P$, where `GraphPump.period n` is defined recursively as $n!$).

**Theorem B3 (Slice-dichotomy and polynomial barriers for $\mathcal{T}$; `RLSliceResult.no_uniform_rule_RL`, `SolRLSignedPolynomial.no_uniform_rule_RL_signed_polynomial`, `SolRLRealPolynomial.no_uniform_rule_RL_real_polynomial`, `RLPumpResult.no_uniform_rule_RL`, `RLPumpResult.no_uniform_rule_HW_RL`).**
*Let $X = \mathbb{N}^d$ with componentwise $\le$, let $\prec$ be any relation incompatible with reversed componentwise $\le$ (in particular the strict order of [EWZ08]), and let $I \colon \Sigma \to (\mathbb{N}^d \to \mathbb{N}^d)$ preserve both $\le$ and $\prec$ and weakly orient all eleven rules of $\mathcal{T}$ under right-to-left composition. If any single map $F \in \{I_f, I_t, I_f \circ I_t, I_t \circ I_f\}$ satisfies `SliceDichotomy F`—while all remaining symbol maps are arbitrary extended-monotone maps—then no rule of $\mathcal{T}$ is uniformly strict. (In the public Lean artifact, the four declarations listed above formally plug `SliceDichotomy` into the $I_f$ branch of Theorem B1; the $I_t$, $I_f \circ I_t$, and $I_t \circ I_f$ cases follow identically by applying Theorem B2 (1) to the corresponding kernel-checked branches of Theorem B1.) In particular, no rule is uniformly strict when every coordinate of $I_f$ (or of $I_t$, $I_f \circ I_t$, or $I_t \circ I_f$) coincides on $\mathbb{N}^d$ with:*
- *(plain Lean 4.36.0 + `Std`, zero Mathlib, for $I_f$)* any natural-valued **integer-coefficient** multivariate polynomial (`SolRLSignedPolynomial`, including all nonnegative-integer polynomials `RLPumpResult`); or
- *(Lean 4.36.0 + pinned Mathlib `fc4f59e5`, for $I_f$)* any natural-valued **real-coefficient** multivariate polynomial on $\mathbb{N}^d$ (`SolRLRealPolynomial`, such as $x(x-1)/2$, `SolRLRealPolynomialControls.choose_two_dominates`).

### 2.4 Theorem E: Two-Branch Barrier on $\mathbb{N} \times A$ Without Pumping

**Theorem E (Unrestricted two-coordinate barrier for plain $\mathcal{T}$; `SolRLTwoBranch.no_uniform_rule_RL_of_total_aux`, `no_uniform_rule_RL_HW2`, `auxiliary_incomparability_of_uniform_rule`).**
*Let $A$ be any nonempty set equipped with a reflexive, transitive relation $\le_A$. Equip $\mathbb{N} \times A$ with componentwise weak order $(x, a) \le (x', a') \iff x \le x' \land a \le_A a'$ (`productLE`) and first-coordinate-strict order of [EWZ08] $(x, a) \prec (x', a') \iff x < x' \land a \le_A a'$ (`productLT`). Let $I \colon \Sigma \to (\mathbb{N} \times A \to \mathbb{N} \times A)$ preserve both $\le$ and $\prec$ and weakly orient all eleven rules of $\mathcal{T}$ under right-to-left composition (**no** polynomial, slice, or pumping hypothesis on any symbol map).*
1. *(Necessary auxiliary incomparability for general partial $\le_A$):* If some rule $(\ell \to r) \in \mathcal{T}$ is uniformly strict, then at every $p \in \mathbb{N} \times A$ the second coordinates of $z_1 = \llbracket 1 R \rrbracket_{\mathrm{RL}}(p)$ and $z_2 = \llbracket 2 R \rrbracket_{\mathrm{RL}}(p)$ are incomparable under $\le_A$: neither $(z_1)_2 \le_A (z_2)_2$ nor $(z_2)_2 \le_A (z_1)_2$.
2. *(Complete barrier for total $\le_A$):* Whenever $\le_A$ is **total** ($\forall a, b \in A,\; a \le_A b \lor b \le_A a$), no rule of $\mathcal{T}$ is uniformly strict. For example, taking $A = \mathbb{N}$ gives $\mathbb{N}^2$ (`no_uniform_rule_RL_HW2`), and taking $A = \mathbb{R}$ gives $\mathbb{N} \times \mathbb{R}$; thus no extended-monotone interpretation on $\mathbb{N}^2$ under the order of [EWZ08]—coupled or contracting (strictly decreasing on positive auxiliary values, such as $\mathrm{reduceAux}$ in Section 5.1)—removes any rule of $\mathcal{T}$.

Theorem E applies specifically to $\mathbb{N} \times A$ with $A$ a nonempty total preorder; it does not cover $\mathbb{N}^d$ for $d \ge 3$ (since $\mathbb{N}^{d-1}$ is not totally ordered) or general well-quasi-orders. Combined with Corollary A2, it excludes extended-monotone rule removal for arbitrary coupled interpretations on $\mathbb{N}^2$ under the order of [EWZ08] in both directions ($\mathcal{T}$ and $\mathcal{T}^{\mathrm{rev}}$), pinpointing $\mathbb{N}^d$ ($d \ge 3$) and general non-total well-quasi-orders as the open frontier for plain $\mathcal{T}$.

---

## 3. Proofs of the Main Theorems

Theorems 1 and 2 establish the general common-context framework and its unary/hybrid corollaries; Theorems A1' and B1 instantiate and extend the framework on mixed-base $\mathcal{T}^{\mathrm{rev}}$ and $\mathcal{T}$ via rational slope windows and modular suffix lifting; Theorem E uses two finite all-eleven-rule derivations together with first-coordinate inflationarity.

### 3.1 Proofs of Theorems 1 and 2 (Common-Context Criterion and Unary/Hybrid Corollaries)

*Proof of Theorem 1 (`UnarySubfamily.increasingSubsequence`, `UnarySubfamily.goodEdge`, `UnaryBarrier.subfamily_criterion`).*
Assume for contradiction that $r = (\ell \to r') \in \mathcal{R}$ is uniformly strict on $X$ ($\forall x \in X,\; \llbracket r' \rrbracket_d(x) \prec \llbracket \ell \rrbracket_d(x)$). Pick any basepoint $x \in X$ and form the sequence $y_n := \llbracket a_n \rrbracket_d(x) \in X$.
1. *Infinite increasing subsequence (`UnarySubfamily.increasingSubsequence`):* We claim there exists a cutoff $k \in \mathbb{N}$ such that every index $i \ge k$ has comparable successors arbitrarily far along the sequence ($\forall N,\; \exists j \ge N,\; y_i \le y_j$). Otherwise, for every $k \in \mathbb{N}$ we may choose an exceptional index $b(k) \ge k$ and a bound $B(k)$ such that $y_{b(k)} \not\le y_j$ for all $j \ge B(k)$. Defining $\mathrm{cut}(0) := 0$ and $\mathrm{cut}(n+1) := \max(\mathrm{cut}(n) + 1,\; B(\mathrm{cut}(n)))$ gives a strictly increasing sequence $\mathrm{cut}(n)$, and applying the good-pair property of the WQO $(X, \le)$ to $n \mapsto y_{b(\mathrm{cut}(n))}$ produces $i < j$ with $y_{b(\mathrm{cut}(i))} \le y_{b(\mathrm{cut}(j))}$. Yet $B(\mathrm{cut}(i)) \le \mathrm{cut}(i+1) \le \mathrm{cut}(j) \le b(\mathrm{cut}(j))$, contradicting the definition of $B(\mathrm{cut}(i))$. Fixing such a cutoff $k$, recursively set $f(0) := k$ and let $f(n+1) > f(n)$ be any index with $y_{f(n)} \le y_{f(n+1)}$. Then $f \colon \mathbb{N} \to \mathbb{N}$ is strictly increasing and, by transitivity of $\le$, satisfies $y_{f(i)} \le y_{f(j)}$ for all $i < j$.
2. *Transport across the common exterior context (`UnaryBarrier.subfamily_criterion`, `marked_excludes`):* Applying the subfamily-hitting hypothesis to $f$ yields indices $i < j$ and a common exterior word $s \in S^*$ with a marked $\mathcal{R}$-derivation
   $$
   \mathrm{ext}_d(a_{f(i)}, s) \to_{\mathcal{R}}^* u \ell v \xrightarrow{\;r\;} u r' v \to_{\mathcal{R}}^* \mathrm{ext}_d(a_{f(j)}, s).
   $$
   By weak monotonicity along the exterior word $s$, the forward comparison $y_{f(i)} \le y_{f(j)}$ transports to $\llbracket \mathrm{ext}_d(a_{f(i)}, s) \rrbracket_d(x) \le \llbracket \mathrm{ext}_d(a_{f(j)}, s) \rrbracket_d(x)$. Chaining weak orientation of all rules of $\mathcal{R}$ along the prefix and suffix segments of the derivation gives
   $$
   \llbracket u \ell v \rrbracket_d(x) \le \llbracket \mathrm{ext}_d(a_{f(i)}, s) \rrbracket_d(x) \le \llbracket \mathrm{ext}_d(a_{f(j)}, s) \rrbracket_d(x) \le \llbracket u r' v \rrbracket_d(x).
   $$
   On the other hand, uniform strictness of $r$ applied to the inner context and propagated across the outer context by strict monotonicity (`contextual`) yields $\llbracket u r' v \rrbracket_d(x) \prec \llbracket u \ell v \rrbracket_d(x)$, contradicting incompatibility ($a \prec b \implies \neg(b \le a)$). $\square$

*Proof of Theorem 2 as corollaries of Theorem 1 (`UnaryBarrier.no_unary`, `zantema_all`, `EasyUnary.noStrictRule`, `schaeffer_all`, `hybrid_core`).*
Each of the four systems admits an explicit parametric one-letter tally family $w_n = p c^n q$ with an all-target-rule derivation $w_{Am+B} \to^* w_{A'm+B'}$ for all $m \ge m_0$, where $A' > A > 0$ and the growth gap is $\Delta(m) = (A' - A)m + (B' - B)$:
1. **Zantema $\mathcal{Z}$** (`zantemaZ_master_chain`): $w_n = \diamond\textsf{h}1^n\diamond$, $\diamond\textsf{h}1^{8m+1}\diamond \to_{\mathcal{Z}}^* \diamond\textsf{h}1^{9m+2}\diamond$ ($m \ge 1$, gap $\Delta(m) = m + 1$), firing all 7 rules via the shortcut chain $8m+1 \mapsto 12m+2 \mapsto 6m+1 \mapsto 9m+2$;
2. **Zantema $\mathcal{W}$** (`EasyUnary.literalPath`, `allMarked`): $w_n = \diamond\textsf{h}1^n\diamond$, $\diamond\textsf{h}1^{2m}\diamond \to_{\mathcal{W}}^* \diamond\textsf{h}1^{3m}\diamond$ ($m \ge 1$, gap $\Delta(m) = m$), using $\textsf{h}11 \to 1\textsf{h}$ ($m$ times), $1\textsf{h}\diamond \to 1\textsf{t}\diamond$ ($1$ time), $1\textsf{t} \to \textsf{t}111$ ($m$ times), and $\diamond\textsf{t} \to \diamond\textsf{h}$ ($1$ time);
3. **Schaeffer $\mathcal{L}$** (`collatzL_master_chain`): $w_n = L i^n R$, $L i^{64m+58} R \to_{\mathcal{L}}^* L i^{81m+75} R$ ($m \ge 0$, gap $\Delta(m) = 17(m + 1)$), firing all 7 rules;
4. **Hybrid $\mathcal{W}''$** (`hybridWpp_master_chain`): $w_n = L f 0 i^n R$, $L f 0 i^{2m} R \to_{\mathcal{W}''_{\mathrm{core}}}^* L f 0 i^{3m+3} R$ ($m \ge 1$, gap $\Delta(m) = m + 3$), firing all 5 core rules of $\mathcal{W}''_{\mathrm{core}} \subseteq \mathcal{W}''$.

To deduce all four barriers directly from Theorem 1 in **either** evaluation direction, set the core sequence to $a_n := p c^n$ for $d = \mathrm{LR}$ and $a_n := c^n q$ for $d = \mathrm{RL}$. Because a unary counter splits **additively** ($p c^k \cdot c^e q = p c^{k+e} q = p c^e \cdot c^k q$), any strictly increasing sequence $f \colon \mathbb{N} \to \mathbb{N}$ contains a linked pair: by the pigeonhole principle modulo $g := A' - A \ge 1$, pick $i_0 < j_0$ with $f(j_0) \equiv f(i_0) \pmod g$ and $f(j_0) - f(i_0)$ large enough that $m := \frac{f(j_0) - f(i_0) - (B' - B)}{g} \ge m_0$ and $A m + B \ge f(i_0)$ (for $g = 1$ in $\mathcal{Z}, \mathcal{W}, \mathcal{W}''$, taking $i_0 = 0$ and $f(j_0) - f(0) \ge f(0) + 4$ suffices immediately; for $g = 17$ in $\mathcal{L}$, taking $f(j_0) - f(i_0) \ge 17(f(i_0) + 1)$ gives $m \ge f(i_0)$ and $64m + 58 > f(i_0)$). Setting $e := (Am + B) - f(i_0) \ge 0$ and common exterior word $s := c^e q$ (for $\mathrm{LR}$) or $s := p c^e$ (for $\mathrm{RL}$) gives $\mathrm{ext}_d(a_{f(i_0)}, s) = w_{Am+B} \to^* w_{A'm+B'} = \mathrm{ext}_d(a_{f(j_0)}, s)$, firing every target rule, so Theorem 1 excludes uniform strictness for every target rule in both directions.

*(Implementation note on the Lean artifact: `UnaryBarrier.lean`, `ContextCriterion.lean`, and `EasyUnary.lean` prove `zantema_all`, `schaeffer_all`, `hybrid_core`, and `EasyUnary.noStrictRule` via the even lighter one-orbit tally lemma `UnaryBarrier.no_unary`, which extracts a single good pair $i < i + t$ along the tally orbit $k \mapsto I_c^k(\text{inner})$, shifts and iterates it by $I_c$-monotonicity to $I_c^n(\text{inner}) \le I_c^{n + tq}(\text{inner})$ for all $n \ge i$ and $q \ge 0$, and instantiates the four chains with $m = t(i+2) - 1$, $m = t(i+1)$, $m = t(i+2) - 1$, and $m = t(i+4) - 3$ respectively—avoiding infinite-subsequence extraction altogether.)* $\square$

### 3.2 Canonical Binary–Ternary Bridge and All-Eleven Rule Coverage

Every positive integer $n \ge 1$ has a unique binary representation $n = 2^m + \sum_{k=0}^{m-1} b_k 2^k$ ($b_k \in \{0, 1\}$), represented by the bit list $\mathrm{encode}(n)$ omitting the leading $1$ (encoded implicitly by $L$) and closed word $\mathrm{closed}(\mathrm{encode}(n)) = L u R$ under $0 \mapsto f$, $1 \mapsto t$. For any $n \ge 1$, $a \ge 0$, and $0 \le B < 2^a$, the word of $2^a n + B$ splits as

$$
\mathrm{closed}(\mathrm{encode}(2^a n + B)) = L \cdot \mathrm{bits}(n) \cdot \mathrm{bits}_a(B) \cdot R,
$$

where $\mathrm{bits}_a(B)$ is the fixed-length $a$-bit suffix of $B$. In particular, since $\mathrm{bits}(2^i) = f^i$, we have $\mathrm{closed}(\mathrm{encode}(2^a 2^i + B)) = L f^i \cdot \mathrm{bits}_a(B) \cdot R$.

Write $S_{\mathrm{col}}(x) = x/2$ (even $x$) and $S_{\mathrm{col}}(x) = (3x+1)/2$ (odd $x$) for the shortcut Collatz map. A *guarded step* requires $x > 1$:
- If $x > 1$ is even, $\mathrm{closed}(\mathrm{encode}(x))$ ends in $fR$ and reduces in $1$ step by $fR \to R$ to $\mathrm{closed}(\mathrm{encode}(x/2))$.
- If $x > 1$ is odd, $\mathrm{closed}(\mathrm{encode}(x))$ ends in $tR$; applying $tR \to 2R$ introduces a carry digit $2$ that sweeps leftwards across every binary digit of $\lfloor x/2 \rfloor$ via the six internal digit rules $f0 \to 0f$, $f1 \to 0t$, $f2 \to 1f$, $t0 \to 1t$, $t1 \to 2f$, $t2 \to 2t$—updating $(b, c)$ to $(b', c')$ via the exact carry equation $3b + c = 2c' + b'$—and exits at $L$ via one of the three $L$-rules $L0 \to Lt$, $L1 \to Lff$, $L2 \to Lft$, producing $\mathrm{closed}(\mathrm{encode}((3x+1)/2))$ in $\lfloor \log_2 x \rfloor + 1$ literal steps.

**Lemma 3.1 (Isolated high prefix, two-zero carry reset, and all-eleven rule coverage; `PowerCliqueHigh.isolatedForm`, `PowerCliqueCoverage`, `PowerCliqueTrace`).**
*Suppose $x = 2^a 2^i + B$ with $i \ge 10$, $a \ge r \ge 6$, and $0 \le B < 2^a$ executes a guarded orbit ending at $y$ consisting of $r$ consecutive odd shortcut steps followed by $v \ge 1$ consecutive halvings, with $s$-th odd-step state $X_s$ satisfying the odd affine identity $2^s(X_s + 1) = 3^s(2^a 2^i + B + 1)$. Then for every $s \le 5$, setting $k := a + i - s - 3$, the odd state $X_s$ has the exact isolated form*

$$
X_s = 2\big(2^{k+2} 3^s + \mathrm{lo}\big) + 1 \qquad\text{with}\qquad \mathrm{lo} < 2^k,
$$

*and the single canonical $\mathcal{T}$-derivation from $\mathrm{closed}(\mathrm{encode}(x))$ to $\mathrm{closed}(\mathrm{encode}(y))$ fires **all eleven** rules of $\mathcal{T}$.*

*Proof.* For $s \le 5$, $i \ge 10$, $s \le a$, and $B < 2^a$, rewriting $2^s(X_s + 1) = 3^s 2^{a+i} + 3^s(B + 1)$ and observing $3^s(B + 1) \le 3^5 \cdot 2^a < 2^8 \cdot 2^a = 2^{a+8} \le 2^{a+i-2} = 2^{s + k + 1}$ bounds the low remainder strictly below $2^{k+1}$; because $X_s$ is odd, $\lfloor X_s / 2 \rfloor = 2^{k+2} 3^s + \mathrm{lo}$ with $\mathrm{lo} < 2^k$ (`PowerCliqueHigh.isolatedForm`). Thus the swept binary word $\mathrm{encode}(\lfloor X_s / 2 \rfloor)$ begins with $\mathrm{encode}(3^s)$ followed by **at least two consecutive `f` bits** separating the high prefix from $\mathrm{lo}$ (`encode_twoZeros`). A carry $c \in \{0, 1, 2\}$ sweeping left across two consecutive `f` bits always resets to carry $0$ in $2$ steps (`twoZeroReset`: $ff0 \to^2 0ff$, $ff1 \to f0t \to 0ft$, $ff2 \to f1f \to 0tf$). After this reset, the sweep processes $\mathrm{encode}(3^s)$ starting from carry $0$ (`seedSweep_afterReset`). Direct inspection of the five seed sweeps $s \in \{0, 1, 2, 3, 5\}$ (`seedInternalCoverage`, `seedBoundaryCoverage`) already covers all six internal rules and all three $L$-rules:
- $s = 0$ ($3^0 = 1$, empty bits): fires $L0 \to Lt$;
- $s = 1$ ($3^1 = 3$, bits $t$): fires $t0 \to 1t$ and $L1 \to Lff$;
- $s = 2$ ($3^2 = 9$, bits $fft$): fires $t0 \to 1t$, $f1 \to 0t$, $f0 \to 0f$, and $L0 \to Lt$;
- $s = 3$ ($3^3 = 27$, bits $tftt$): fires $t0$, $t1 \to 2f$, $f2 \to 1f$, and $L2 \to Lft$;
- $s = 5$ ($3^5 = 243$, bits $tttfftt$): fires $t0, t1, f2, f1, t2 \to 2t$, and $L2 \to Lft$.
Combined with $tR \to 2R$ (fired at each odd step, $r \ge 6$) and $fR \to R$ (fired at each halving, $v \ge 1$), every rule of $\mathcal{T}$ occurs in the single canonical derivation (`canonicalTrace_traced`). $\square$

### 3.3 Rational Slope Windows and Modular Suffix Lifting

**Lemma 3.2 (Slope windows and modular suffix lifting; `PowerCliqueWindow.approximationWindow`, `PowerCliqueSlopes`, `PowerCliquePeriod`, `PowerCliqueLift`, `PowerCliqueBarrier.all_rule_hits`).**
*For every $i \ge 10$ and every $d > 0$, there exist $h \ge 8$, $r \ge 7$, $a > r$, and $0 \le B < 2^a$ such that the guarded Collatz trajectory from $x = 2^a 2^i + B$ to $y = 2^a 2^{i + hd} + B$ executes $r$ odd shortcut steps followed by $v = hd$ halvings, and its canonical $\mathcal{T}$-derivation uses all eleven rules.*

*Proof.* Set $M := 2^{i+2} \ge 4$. We first construct integers $h \ge 8$ and $r \in \mathbb{N}$ such that, with $v := hd \ge 8d \ge 8 \ge 2$, the ratio $(3/2)^r$ approaches $2^{2v}$ from **below** inside the relative window

$$
\frac{M}{M + 1} \cdot 2^{2v} < \left(\frac{3}{2}\right)^{r} < 2^{2v},
$$

equivalently $3^r < 2^{r + 2v}$ and $M \cdot 2^{r + 2v} < (M + 1) \cdot 3^r$ (`PowerCliqueSlopes.slopeGaps`):
1. *Normalized multiples and pigeonhole:* For each $k \in \mathbb{N}$, set $v_k := 8kd$ and let $r_k \in \mathbb{N}$ be the unique exponent satisfying $3^{r_k} \le 2^{r_k + 2v_k} < \frac{3}{2} \cdot 3^{r_k}$ (guaranteed because $2^{r + 2v_k} / 3^r$ starts at $2^{2v_k} \ge 1$ and falls below $1$ at $r = 2(2v_k + 1)$ since $8^m < 9^m$). The map $k \mapsto \lfloor M \cdot 2^{r_k + 2v_k} / 3^{r_k} \rfloor$ takes values in $\{0, \dots, 2M - 1\}$, so by the pigeonhole principle two indices $j < k$ collide. Setting $h_0 := 8(k - j) \ge 8$ and $s := r_k - r_j \ge 0$ (monotonicity of $r_k$ in $v_k$ follows from $2^t \le 3^t$), dividing out the common factors yields $2^{s + 2h_0 d} \ne 3^s$ (parity, as $h_0 d > 0$) and two-sided closeness
   $$
   M \cdot 2^{s + 2h_0 d} < (M + 1) \cdot 3^s \qquad\text{and}\qquad M \cdot 3^s < (M + 1) \cdot 2^{s + 2h_0 d}.
   $$
2. *Orienting onto the upper side:* If $3^s < 2^{s + 2h_0 d}$, set $(h, r) := (h_0, s)$. Otherwise write $u := 2^{s + 2h_0 d}$ and $w := 3^s$, so $1 \le u < w$ and $s > 0$. Since $M \ge 2$ and $M w < (M+1) u$, we have $2w < 3u$; on the other hand, Bernoulli's inequality $(u + n) u^n \le u (u + 1)^n \le u w^n$ evaluated at $n := u$ yields $2 u^{u+1} \le u w^u$, hence $2 u^u \le w^u$ and $3 u^u < 4 u^u \le 2 w^u$. Taking the smallest $n \ge 1$ with $3 u^{n+1} \le 2 w^{n+1}$ (so $2 w^n < 3 u^n$) and setting $h := h_0 n \ge 8$ and $r := sn - 1$ places $2^{r + 2hd} / 3^r = \frac{3}{2} (u/w)^n$ directly inside the target window: $3^r < 2^{r + 2hd}$ and $M \cdot 2^{r + 2hd} < (M + 1) \cdot 3^r$.

Now set $v := hd \ge 8 \ge 2$, $A := 3^r$, $P := 2^{r + 2v}$, $Q := 2^{r+v}$, $D := A - Q$, and $e := Q \cdot 2^{i+v} - A \cdot 2^i = 2^i(P - A)$ (`PowerCliqueWindow.approximationWindow`). From $M(P - A) < A$ and $M = 4 \cdot 2^i \ge 4$ we obtain $4e < A$ and $4P < 5A$. Since $v \ge 2$, we have $P = 2^v Q \ge 4Q$ and $P = 2^{2v} \cdot 2^r \ge 16 \cdot 2^r$, hence:
- $64 \cdot 2^r \le 4P < 5A = 5 \cdot 3^r$, which fails for every $r \le 6$ (at $r = 6$, $64 \cdot 2^6 = 4096 > 3645 = 5 \cdot 3^6$), forcing $r \ge 7$ (and in particular $r \ge 6$ as needed by Lemma 3.1);
- $16 Q \le 4P < 5A$, forcing $D = A - Q > 0$ and $4e < A \implies e < A - Q = D$, so $0 < e < D$.

Since $D = 3^r - 2^{r+v}$ is positive and odd, pigeonhole on powers of $2$ modulo $D$ supplies a positive period $p > 0$ with $D \mid (2^p - 1)$ (`PowerCliquePeriod.existsLiftPeriod`). Choose a large exponent $a > r$ satisfying both $C := 3^r - 2^r \le 2^a e$ and $D \mid (2^{a + i + v} - 1)$ (`existsLargeExponent`). Setting

$$
B := \frac{2^a e - C}{D}
$$

gives three exact arithmetic facts (`PowerCliqueLift.powerSuffix`):
1. *Exact divisibility:* Write $E_r = 2^r$, $n = 2^i$, $m = 2^{i+v}$, and $t = 2^a$, so $Qn = 2^{r+v+i} = E_r m$, $C = A - E_r = D + (Q - E_r)$, and $e = Qm - An$. Then
   $$
   (te - C) + D(tn + 1) = t(Qm - An + Dn) - (C - D) = t(Qm - Qn) - (Q - E_r) = t(Qm - E_r m) - (Q - E_r) = (Q - E_r)(tm - 1).
   $$
   Because $D \mid (tm - 1) = (2^{a + i + v} - 1)$ and $D \mid D(tn + 1)$, it follows immediately that $D \mid (2^a e - C)$.
2. *Strict suffix bound:* Since $e < D$ and $C \ge 0$, we have $BD = 2^a e - C < 2^a D$, hence $0 \le B < 2^a$.
3. *Exact Collatz orbit identity:*
   $$
   3^r \big((2^a 2^i + B) + 1\big) = 2^r + 2^{r+v} \big(2^a 2^{i+v} + B\big).
   $$
   Reading this identity modulo $2^r$ shows $2^r \mid (x + 1)$ (since $3^r$ is odd), so $x = 2^a 2^i + B$ performs $r$ consecutive odd shortcut steps to reach $x' = \frac{3^r(x+1)}{2^r} - 1 = 2^v(2^a 2^{i+v} + B)$, and dividing by $2^v$ executes $v$ consecutive halvings to $y = 2^a 2^{i+v} + B$. All intermediate states exceed $1$, and Lemma 3.1 applies directly to yield an eleven-rule canonical derivation. $\square$

### 3.4 Proof of Theorem A1' and Corollaries A1, A2 ($\mathcal{T}^{\mathrm{rev}}$)

*Corollary A1 as an instance of Theorem 1 via Lemma 3.2.* Composing the ratio windows of Lemma 3.2 (`PowerCliqueInfinite.Window.trans`) along a sparse strictly increasing exponent sequence $e \colon \mathbb{N} \to \mathbb{N}$ (`PowerCliqueTrace.infinite_linked_powers_one_trace`) supplies, for **every** pair $u < v$, a fresh common suffix $(a, B)$ with $0 \le B < 2^a$ and an eleven-rule derivation from $L f^{e(u)} \cdot \mathrm{bits}_a(B) R$ to $L f^{e(v)} \cdot \mathrm{bits}_a(B) R$. Setting $a_k := L f^{e(k)}$ and exterior suffix $s_{u,v} := \mathrm{bits}_a(B) R$ makes the link graph of Theorem 1 (in direction $\mathrm{LR}$) the **complete** graph on $\mathbb{N}$: every infinite subfamily $f$ hits a link immediately at $(0, 1)$, so Corollary A1 follows at once from Theorem 1.

*Proof of the sharper Theorem A1' (`OnePair.no_strict_reachable`, `OnePair.no_uniform_rule_LR`, `OnePair.prefix_antichain_of_fR`).*
Suppose $p \in X$ and $i < j$ satisfy $p_i \le p_j$ where $p_n := \llbracket L f^n \rrbracket_{\mathrm{LR}}(p)$, and assume for contradiction that some rule $r_* = (\ell_* \to r_*') \in \mathcal{T}$ is strict at every word-reachable state $\llbracket u \rrbracket_{\mathrm{LR}}(p)$. Even when $i < 10$, shifting both indices by $10$ using $I_f$-monotonicity (`OnePair.shift_pair`) yields $m := i + 10 \ge 10$, $d := j - i > 0$, and $p_m \le p_{m+d}$. Induction on $h \ge 0$ amplifies this to

$$
\forall h \in \mathbb{N},\qquad p_m \le p_{m + hd}.
$$

Invoke Lemma 3.2 for $(m, d)$ to obtain $h \ge 8$, $a > r \ge 7$, and $0 \le B < 2^a$ linking $x = 2^a 2^m + B$ to $y = 2^a 2^{m+hd} + B$ via a finite canonical derivation (of $r$ odd shortcut sweeps and $hd$ halvings) containing a marked occurrence of $r_*$ in context $u \ell_* v \to u r_*' v$:

$$
\mathrm{closed}(\mathrm{encode}(x)) \to^{s_1} u \ell_* v \xrightarrow{\;r_*\;} u r_*' v \to^{s_2} \mathrm{closed}(\mathrm{encode}(y))
$$

for finite step counts $s_1, s_2 \ge 0$. Let $w_{\mathrm{suf}} := \mathrm{bits}_a(B) \cdot R$. Under left-to-right composition, $\llbracket \mathrm{closed}(\mathrm{encode}(x)) \rrbracket_{\mathrm{LR}}(p) = \llbracket w_{\mathrm{suf}} \rrbracket_{\mathrm{LR}}(p_m)$ and $\llbracket \mathrm{closed}(\mathrm{encode}(y)) \rrbracket_{\mathrm{LR}}(p) = \llbracket w_{\mathrm{suf}} \rrbracket_{\mathrm{LR}}(p_{m+hd})$. Weak monotonicity along $w_{\mathrm{suf}}$ transports $p_m \le p_{m+hd}$ to $\llbracket \mathrm{closed}(\mathrm{encode}(x)) \rrbracket_{\mathrm{LR}}(p) \le \llbracket \mathrm{closed}(\mathrm{encode}(y)) \rrbracket_{\mathrm{LR}}(p)$. Chaining weak orientation along the $s_1$ steps before and $s_2$ steps after the marked step yields

$$
\llbracket u \ell_* v \rrbracket_{\mathrm{LR}}(p) \le \llbracket \mathrm{closed}(\mathrm{encode}(x)) \rrbracket_{\mathrm{LR}}(p) \le \llbracket \mathrm{closed}(\mathrm{encode}(y)) \rrbracket_{\mathrm{LR}}(p) \le \llbracket u r_*' v \rrbracket_{\mathrm{LR}}(p).
$$

Yet strictness of $r_*$ at the reachable state $q = \llbracket u \rrbracket_{\mathrm{LR}}(p)$, propagated across $v$ by strict monotonicity, gives $\llbracket u r_*' v \rrbracket_{\mathrm{LR}}(p) \prec \llbracket u \ell_* v \rrbracket_{\mathrm{LR}}(p)$, contradicting compatibility ($a \prec b \implies \neg(b \le a)$).

For the antichain corollary (`prefix_antichain_of_fR`), assume $fR \to R$ is strict at every state reachable from $p$. Forward comparison $p_i \le p_j$ ($i < j$) is barred immediately by the first part. Reverse comparison $p_j \le p_i$ ($i < j$) is barred because weak orientation of $fR \to R$ gives $I_R(p_i) \le I_R(p_{i+1}) \le \cdots \le I_R(p_j)$, while applying $I_R$-monotonicity to $p_j \le p_i$ gives $I_R(p_j) \le I_R(p_i)$, forcing $I_R(p_{i+1}) \le I_R(p_i)$—contradicting strictness of $fR \to R$ at $p_i = \llbracket L f^i \rrbracket_{\mathrm{LR}}(p)$.

*(Note on Lean Corollaries A1 and A2: in `v1.1.0`, `PowerCliqueResult.no_uniform_rule_LR` derives Corollary A1 directly from a single WQO good pair on $n \mapsto \llbracket L f^{n+10} \rrbracket_{\mathrm{LR}}(p)$ via Lemma 3.2. For Corollary A2, induction on $d$ proves Dickson's lemma [Dic13] (`dicksonSubseq`), establishing that $(\mathbb{N}^{d+1}, \le_{\mathrm{comp}})$ is a `WQO`, and the order of [EWZ08] (`firstLT`) is incompatible with reversed componentwise $\le$.)* $\square$

### 3.5 Proof of Theorems B1, B2, and B3 ($\mathcal{T}$)

*Proof of Theorem B1 (`RLPumpBridge.no_uniform_rule`, `SolTPumpBridge.no_uniform_rule`, `SolMixedComparison.no_uniform_rule`).*
Let $F \in \{I_f, I_t, I_f \circ I_t, I_t \circ I_f\}$ satisfy $\forall x \in X,\; F^K(x) \le F^{K+T}(x)$ with $T > 0$, and suppose some rule $r_* \in \mathcal{T}$ is uniformly strict in right-to-left composition. Pick any $p \in X$ and set $i := K + 10$. Applying weak monotonicity of $F$ shifts and amplifies the uniform pumping inequality to $\forall h \in \mathbb{N},\; \forall x \in X,\; F^i(x) \le F^{i + hT}(x)$.

1. **Binary-zero pump $F = I_f$ (`RLPumpBridge.no_uniform_rule`).** Invoke Lemma 3.2 with $(i, T)$ to obtain $h \ge 8$, $a > r \ge 7$, and $0 \le B < 2^a$ linking $x = 2^a 2^i + B$ to $y = 2^a 2^{i+hT} + B$ with a marked occurrence of $r_*$ in context $u \ell_* v \to u r_*' v$. Define the suffix state $q := \llbracket \mathrm{bits}_a(B) \cdot R \rrbracket_{\mathrm{RL}}(p)$. Under right-to-left composition (`RLPumpBridge.close_power`),
   $$
   \llbracket \mathrm{closed}(\mathrm{encode}(2^a 2^n + B)) \rrbracket_{\mathrm{RL}}(p) = I_L\big(I_f^n(q)\big).
   $$
   Instantiating $I_f^i(q) \le I_f^{i+hT}(q)$ and applying $I_L$-monotonicity yields $\llbracket \mathrm{closed}(\mathrm{encode}(x)) \rrbracket_{\mathrm{RL}}(p) \le \llbracket \mathrm{closed}(\mathrm{encode}(y)) \rrbracket_{\mathrm{RL}}(p)$. Chaining weak orientation before and after the marked occurrence of $r_*$ gives $\llbracket u \ell_* v \rrbracket_{\mathrm{RL}}(p) \le \llbracket u r_*' v \rrbracket_{\mathrm{RL}}(p)$, while uniform strictness at $\llbracket v \rrbracket_{\mathrm{RL}}(p)$ propagated leftwards across $u$ by strict monotonicity yields $\llbracket u r_*' v \rrbracket_{\mathrm{RL}}(p) \prec \llbracket u \ell_* v \rrbracket_{\mathrm{RL}}(p)$, contradicting compatibility.

2. **Binary-one pump $F = I_t$ (`SolTPumpBridge.no_uniform_rule`).** Because $\mathrm{encode}(2^{n+1} - 1) = t^n$ (`encode_ones`), the word for $2^a(2^{n+1} - 1) + B$ ($0 \le B < 2^a$) evaluates right-to-left as $I_L(I_t^n(q))$ (`close_ones`). To link all-ones prefixes via $r$ odd steps and $v = hT$ halvings, `SolTPumpSlopes.slopeGapsAbove` orients the rational approximation onto the **opposite** side of $2^{2v}$ ($2^{r+2v} < 3^r$ and $M \cdot 3^r < (M+1) \cdot 2^{r+2v}$ for $M = 2^{i+3}$), yielding $h > 0$, $r \ge 6$, $2^{r+v} < 3^r$, and $0 < e < D := 3^r - 2^{r+v}$ for $e := 3^r 2^{i+1} - 2^{r+v} 2^{i+v+1}$. Setting $C := (3^r - 2^r + 2^a e)/D$ for a large exponent $a > r$ with $D \mid (2^{a+i+v+1} - 1)$ and taking the complemented suffix $B := 2^a - C$ (`SolTPumpLift.tOrbitFromGaps`) satisfies $B + 1 < 2^a$ and the exact orbit identity $3^r(x + 1) = 2^r(2^v y + 1)$ between $x = 2^a(2^{i+1}-1) + B$ and $y = 2^a(2^{i+v+1}-1) + B$. Along the first six odd steps, the high prefix is isolated by two consecutive `t` bits, which reset any incoming carry to carry $2$, and the sweeps after $s$ previous odd shortcut steps, $s \in \{1, 2, 5\}$, cover all six internal rules and all three $L$-rules while odd/even steps supply $tR \to 2R$ and $fR \to R$ (`SolTPumpCoverage.marked_ones_block`). Instantiating $I_t^i(q) \le I_t^{i+hT}(q)$ at $q := \llbracket \mathrm{bits}_a(B) \cdot R \rrbracket_{\mathrm{RL}}(p)$ contradicts uniform strictness exactly as above.

3. **Alternating pumps $F = I_f \circ I_t$ and $F = I_t \circ I_f$ (`SolMixedComparison.no_uniform_rule`).** Set $\mathrm{head}(\mathrm{false}, n) := (ft)^n$ with carry digit $c_{\mathrm{false}} := 0$ ($\mathrm{offset} = 1$) and $\mathrm{head}(\mathrm{true}, n) := f(tf)^n$ with carry digit $c_{\mathrm{true}} := 1$ ($\mathrm{offset} = 2$), and define $\mathrm{word}(b, n, \mathrm{low}) := L \cdot \mathrm{head}(b, n) \cdot c_b \cdot \mathrm{low} \cdot R$ (`SolMixedPrefix`). Induction gives the exact payload identity $3 \cdot \mathrm{value}(\mathrm{head}(b, n)) + c_b = 2^{2n + \mathrm{offset}(b) + 1} - 1$ (`head_value`). Applying `SolTPumpSlopes.slopeGapsAbove` and `SolTPumpLift.tOrbitFromGaps` with base exponent $i' := 2i + \mathrm{offset}(b)$ and stride $d' := 20 T$ gives an all-ones lift $x \to^{r} 2^v y \to^{v} y$ with $v = h d' = 2(10hT) \ge 20$ and $r - 1 \ge 6$. Sweeping the source ternary digit $c_b$ leftwards reduces $\mathrm{word}(b, i, \mathrm{bits}_a(B))$ to the exact all-ones word $\mathrm{closed}(\mathrm{encode}(x))$ (`SolMixedSourceSweep.sourceSweep`); executing the first $r - 1$ odd steps marks all ten non-$fR$ rules (`SolTPumpCoverage.marked_without_even`); the $r$-th odd sweep halts right at the target ternary digit $c_b$ ahead of $\mathrm{bits}_a(B) f^v R$ (`SolMixedFinalSweep.odd_partial_sweep`); and $v$ applications of $fR \to R$ erase the $v$ trailing zeros to reach $\mathrm{word}(b, i + 10hT, \mathrm{bits}_a(B))$ while marking $fR \to R$ (`SolMixedMarked.allrules`). Evaluating right-to-left yields $I_L(\llbracket \mathrm{lead}(b) \rrbracket_{\mathrm{RL}}(F^n(q')))$ at $q' := \llbracket c_b \cdot \mathrm{bits}_a(B) \cdot R \rrbracket_{\mathrm{RL}}(p)$ (`word_eval`), so instantiating $F^i(q') \le F^{i + 10hT}(q')$ contradicts uniform strictness of every rule. $\square$

*Proof of Theorem B2 (1) (`UniformSliceThreshold.threshold`, `exists_drop`, `uniform_pump`, `CutCells.uniform_pump`).*
Let $F \colon \mathbb{N}^d \to \mathbb{N}^d$ be coordinatewise monotone and satisfy `SliceDichotomy F`. For any cutoff $C \in \mathbb{N}$ and $x \in \mathbb{N}^d$, define the capped vector $\mathrm{cap}_C(x)_k := \min(x_k, C)$ and the coordinate update $x[i := t]_k := t$ if $k = i$ and $x_k$ otherwise. A *cut-cell* at cutoff $C$ is a level set $U = \{z \in \mathbb{N}^d \mid \mathrm{cap}_C(z) = c\}$; there are $(C + 1)^d$ cut-cells. Say that $F$ satisfies the *drop-dominance property* `CutCells.Drop C F` if

$$
\forall x, y \in \mathbb{N}^d,\quad \mathrm{cap}_C(x) = \mathrm{cap}_C(y) \implies \forall j,\; F(y)_j < F(x)_j \implies \exists i,\; y_i < x_i \land \forall z \in \mathbb{N}^d,\; \mathrm{cap}_C(z) = \mathrm{cap}_C(x) \implies z_i \le F(z)_j.
$$

Write $\mathrm{Const}(x, i, j)$ for $\forall t,\; F(x[i := t])_j = F(x[i := 0])_j$ and $\mathrm{Bound}(x, i, j, C)$ for $\forall t \ge C,\; t \le F(x[i := t])_j$.
1. **Per-pair uniform cutoff.** Fix coordinates $i, j \in \{0, \dots, d-1\}$. We claim there exists $C_{i,j} \in \mathbb{N}$ such that every $x \in \mathbb{N}^d$ satisfies either $\mathrm{Const}(x, i, j)$ or $\mathrm{Bound}(\mathrm{cap}_{C_{i,j}}(x), i, j, C_{i,j})$. Suppose not; then for every $C \in \mathbb{N}$ choose a counterexample $x(C) \in \mathbb{N}^d$ violating both conditions. By Dickson's lemma (`PowerCliqueHW.dicksonSubseq`), there is a strictly increasing index sequence $\mathrm{idx}(0) < \mathrm{idx}(1) < \cdots$ such that $x(\mathrm{idx}(0)) \le x(\mathrm{idx}(n))$ coordinatewise for all $n \in \mathbb{N}$. Since $\neg\mathrm{Const}(x(\mathrm{idx}(0)), i, j)$, `SliceDichotomy F` yields $T_0 \in \mathbb{N}$ with $\mathrm{Bound}(x(\mathrm{idx}(0)), i, j, T_0)$. Let $M := \max_{k < d} x(\mathrm{idx}(0))_k$ and set $n := \max(M, T_0)$. Because $\mathrm{idx}$ is strictly increasing, $\mathrm{idx}(n) \ge n \ge \max(M, T_0)$, so for every coordinate $k < d$,
   $$
   x(\mathrm{idx}(0))_k \le \min\big(x(\mathrm{idx}(n))_k,\; \mathrm{idx}(n)\big) = \mathrm{cap}_{\mathrm{idx}(n)}(x(\mathrm{idx}(n)))_k.
   $$
   Coordinatewise monotonicity of $F$ therefore yields, for every $t \ge \mathrm{idx}(n) \ge T_0$,
   $$
   t \le F\big(x(\mathrm{idx}(0))[i := t]\big)_j \le F\big(\mathrm{cap}_{\mathrm{idx}(n)}(x(\mathrm{idx}(n)))[i := t]\big)_j,
   $$
   which is $\mathrm{Bound}(\mathrm{cap}_{\mathrm{idx}(n)}(x(\mathrm{idx}(n))), i, j, \mathrm{idx}(n))$, contradicting the choice of $x(\mathrm{idx}(n))$.
2. **Single global cutoff across all pairs (`threshold`).** Set $C := \max_{i, j < d} C_{i,j}$. Since $C_{i,j} \le C$ implies $\mathrm{cap}_{C_{i,j}}(x) \le \mathrm{cap}_C(x)$ coordinatewise, monotonicity preserves `Bound`, yielding a single $C \in \mathbb{N}$ such that $\forall x \in \mathbb{N}^d,\; \forall i, j,\; \mathrm{Const}(x, i, j) \lor \mathrm{Bound}(\mathrm{cap}_C(x), i, j, C)$.
3. **Deriving `CutCells.Drop C F` (`exists_drop`).** Suppose $\mathrm{cap}_C(x) = \mathrm{cap}_C(y)$ and $F(y)_j < F(x)_j$. Interpolate coordinate-by-coordinate via $m_k \in \mathbb{N}^d$ ($0 \le k \le d$) defined by $(m_k)_l := x_l$ for $l < k$ and $y_l$ for $l \ge k$, so $m_0 = y$ and $m_d = x$. Since $F(m_0)_j < F(m_d)_j$, some index $i = k < d$ satisfies $F(m_k)_j < F(m_{k+1})_j$. Because $m_k = m_k[i := y_i]$ and $m_{k+1} = m_k[i := x_i]$, monotonicity forces $y_i < x_i$, and $F(m_k)_j \ne F(m_{k+1})_j$ forces $\neg\mathrm{Const}(m_k, i, j)$. By Step 2, $\mathrm{Bound}(\mathrm{cap}_C(m_k), i, j, C)$ holds. Moreover, $\mathrm{cap}_C(m_k) = \mathrm{cap}_C(x)$ (as $\mathrm{cap}_C(x) = \mathrm{cap}_C(y)$), and $y_i < x_i$ with $\min(x_i, C) = \min(y_i, C)$ forces $C \le x_i$. Hence for every $z \in \mathbb{N}^d$ with $\mathrm{cap}_C(z) = \mathrm{cap}_C(x)$, we have $\min(z_i, C) = \min(x_i, C) = C$ (so $C \le z_i$) and $\mathrm{cap}_C(m_k)[i := z_i] \le z$ coordinatewise (for $l \ne i$, $\mathrm{cap}_C(m_k)_l = \mathrm{cap}_C(z)_l \le z_l$). Applying `Bound` and monotonicity gives
   $$
   z_i \le F\big(\mathrm{cap}_C(m_k)[i := z_i]\big)_j \le F(z)_j,
   $$
   establishing `CutCells.Drop C F`.
4. **Cut-cell periodicity and dominance-graph pumping (`CutCells.uniform_pump`, `GraphPump.pump`).** By `CutCells.cap_stable`, `Drop C F` implies that $\mathrm{cap}_C(F(x))$ depends only on $\mathrm{cap}_C(x)$ (if $F(y)_j < F(x)_j$ within a cut-cell, the witness coordinate $i$ has $y_i < x_i$ and $\min(y_i, C) = \min(x_i, C)$, so $C \le y_i \le F(y)_j < F(x)_j$, and both outputs saturate at $C$). Since $\mathrm{cap}_C(x)$ takes at most $(C + 1)^d$ values, pigeonhole over the finite cell automaton yields $N \in \mathbb{N}$ and a common period $P > 0$ such that $G := F^P$ fixes every reached cut-cell $U = \{z \mid \mathrm{cap}_C(z) = \mathrm{cap}_C(F^N(x))\}$. Because `CutCells.Drop C` is preserved under composition (`drop_comp`, `drop_iter`), $G$ satisfies `Drop C G`. Define the *dominance graph* of $G$ on $U$ as the directed graph on $\{0, \dots, d-1\}$ having edge $i \to j$ whenever $\forall w \in U,\; w_i \le G(w)_j$. By `Drop C G`, every coordinate drop $G(u)_j < G(v)_j$ in $U$ has an incoming dominance edge $i \to j$ with $u_i < v_i$. For $z := F^N(x) \in U$, tracing any failure of $G^d(z)_j \le G^{d + d!}(z)_j$ backward $d$ steps in $U$ yields a directed path $s_0 \to s_1 \to \cdots \to s_d = j$, indexed in forward time, along which $G^k(z)_{s_k} > G^{k + d!}(z)_{s_k}$ for all $0 \le k \le d$. By the pigeonhole principle some vertex repeats ($s_a = s_b$ with $0 \le a < b \le d$), forming a directed cycle of length $L = b - a \mid d!$; iterating that cycle $d!/L$ times from $G^a(z) \in U$ gives $G^a(z)_{s_a} \le G^{a + d!}(z)_{s_a}$, contradicting $G^a(z)_{s_a} > G^{a + d!}(z)_{s_a}$. Hence $F^{N + dP}(x) \le F^{N + dP + d! P}(x)$ uniformly on $\mathbb{N}^d$. $\square$

*Proof of Theorem B2 (2) (`RLPumpResult.dimension_uniform`, `PolyFaces.drop_witness`, `SupportPeriod`, `GraphPump`, `PolyIteration`).*
For a nonnegative-integer polynomial map $F \colon \mathbb{N}^d \to \mathbb{N}^d$ (`PolyFaces.PMap d`), the cutoff $C = 1$ yields `Drop 1 F` directly by structural induction on each coordinate polynomial $p$ (`PolyFaces.drop_witness`): note that $\mathrm{cap}_1(z) = \mathrm{cap}_1(x)$ fixes the exact positive-support face $0 < z_k \iff 0 < x_k$, so every polynomial $q$ satisfies $0 < q(z) \iff 0 < q(x)$ on that face (`PolyFaces.eval_pos_iff`). For $p(y) < p(x)$ on a face: constants never decrease; a variable $x_i$ witnesses itself ($z_i \le z_i$); for a sum $p_1 + p_2$, at least one summand drops and dominates its witness inside the sum; and for a product $p_1 \cdot p_2$, strict drop $p_1(y)p_2(y) < p_1(x)p_2(x)$ forces $0 < p_1(x)$ and $0 < p_2(x)$, hence $p_1(z) \ge 1$ and $p_2(z) \ge 1$ everywhere on the face, so the witness $i$ of whichever factor dropped satisfies $z_i \le p_1(z) \le p_1(z)p_2(z)$ (or likewise for $p_2$). Because $\mathrm{cap}_1(x) \in \{0, 1\}^d$ has only $2^d$ faces, the finite automaton on $\{0, 1\}^d$ enters its periodic cycles by $N = 2^d$ steps with universal period $P = (2^d)!$ (`SupportPeriod.uniform_period_at`), and Step 4 gives the witnesses $K = 2^d + d(2^d)!$ and $T = d!(2^d)!$ independently of $F$ and its degree. $\square$

*Proof of Theorem B3 (`RLSliceResult`, `SolRLSignedPolynomial`, `SolRLRealPolynomial`).*
Combining Theorem B1 with Theorem B2 (1) proves `RLSliceResult.no_uniform_rule_RL` (and identically yields the corresponding conclusions when $I_t$, $I_f \circ I_t$, or $I_t \circ I_f$ satisfies `SliceDichotomy`). For integer-coefficient polynomials (`SolRLSignedPolynomial`), every unary slice $g(n) = p(x[i := n])$ satisfies $n \mid (g(n) - g(0))$ (`dvd_slice_difference`); if $g$ is monotone and nonconstant, then $g(n_0) > g(0)$ for some $n_0$, and for all $n \ge n_0$ divisibility forces $g(n) - g(0) \ge n$, hence $g(n) \ge n$ (`SolRLSliceClipping.constantOrEventuallyDominatesOfDvd`), establishing `SliceDichotomy` without Mathlib. For natural-valued real-coefficient multivariate polynomials on $\mathbb{N}^d$ (`SolRLRealPolynomial`), specialising all other coordinates yields a univariate real polynomial $p \in \mathbb{R}[X]$ agreeing with the monotone slice $g \colon \mathbb{N} \to \mathbb{N}$ on $\mathbb{N}$ (`natural_valued_polynomial_slice`): if $\deg p = 0$ then $g$ is constant; if $\deg p \ge 2$ then $p(t)/t \to +\infty$, so $g(t) \ge t$ eventually; if $\deg p = 1$, $p(t) = a t + b$ with $a > 0$, then the forward difference $g(t+1) - g(t) = a$ is a positive integer, so $a \ge 1$ and again $g(t) \ge t$ eventually. Thus `SliceDichotomy` holds, and Theorem B1 + Theorem B2 (1) apply. $\square$

### 3.6 Proof of Theorem E (Two-Branch Barrier on $\mathbb{N} \times A$)

*Proof of Theorem E (`SolRLTwoBranch.no_uniform_rule_RL_of_total_aux`, `no_uniform_rule_RL_HW2`, `auxiliary_incomparability_of_uniform_rule`).*
Because every symbol map $I_s$ preserves $\prec$ (`productLT`) and $(x, a) \prec (x+1, a)$ holds for all $(x, a) \in \mathbb{N} \times A$, induction on $x \in \mathbb{N}$ shows that **every symbol map is inflationary in the first coordinate**: $(I_s(x, a))_1 \ge x$ for all $s \in \Sigma$ and $(x, a) \in \mathbb{N} \times A$. Fix any $p \in \mathbb{N} \times A$ and define $z_1 := \llbracket 1 R \rrbracket_{\mathrm{RL}}(p)$ and $z_2 := \llbracket 2 R \rrbracket_{\mathrm{RL}}(p)$. Weak orientation of $fR \to R$ gives $I_R(p) \le I_f(I_R(p))$; combining with $f2 \to 1f$ and $t1 \to 2f$ under right-to-left evaluation yields

$$
z_1 = \llbracket 1 R \rrbracket_{\mathrm{RL}}(p) \le \llbracket 1 f R \rrbracket_{\mathrm{RL}}(p) \le \llbracket f 2 R \rrbracket_{\mathrm{RL}}(p) = I_f(z_2), \qquad
z_2 = \llbracket 2 R \rrbracket_{\mathrm{RL}}(p) \le \llbracket 2 f R \rrbracket_{\mathrm{RL}}(p) \le \llbracket t 1 R \rrbracket_{\mathrm{RL}}(p) = I_t(z_1).
$$

Suppose some rule $r_* \in \mathcal{T}$ is uniformly strict, and assume for contradiction that $(z_1)_2$ and $(z_2)_2$ are comparable under $\le_A$:
- **Branch 1: $(z_2)_2 \le_A (z_1)_2$.** From $(z_2)_1 \le (I_f(z_2))_1$ (first-coordinate inflationarity) and $(z_2)_2 \le_A (z_1)_2 \le_A (I_f(z_2))_2$, we obtain $z_2 \le I_f(z_2)$ in *both* coordinates. Applying $I_f$-monotonicity and transitivity gives $I_f^2(z_2) \le I_f^4(z_2)$, and transporting across the prefix $Lft$ gives $\llbracket L f t f f 2 R \rrbracket_{\mathrm{RL}}(p) \le \llbracket L f t f f f f 2 R \rrbracket_{\mathrm{RL}}(p)$. Yet there exists an explicit **32-step** derivation $Lftff2R \to^{32} Lftffff2R$ firing all eleven rules of $\mathcal{T}$ (passing through the binary words $62 \to 31 \to 47 \to 71 \to 107 \to 161$):
  $$
  \begin{aligned}
  Lftff2R &\to Lftf1fR \to Lft0tfR \to Lf1ttfR \to L0tttfR \to LttttfR \to LttttR \to Lttt2R \\
  &\to Ltt2tR \to Lt2ttR \to L2tttR \to LfttttR \to Lfttt2R \to Lftt2tR \to Lft2ttR \to Lf2tttR \\
  &\to L1ftttR \to LffftttR \to Lffftt2R \to Lffft2tR \to Lfff2ttR \to Lff1fttR \to Lf0tfttR \to L0ftfttR \\
  &\to LtftfttR \to Ltftft2R \to Ltftf2tR \to Ltft1ftR \to Ltf2fftR \to Lt1ffftR \to L2fffftR \to LftfffftR \to Lftffff2R.
  \end{aligned}
  $$
  Isolating the occurrence of $r_*$ in this 32-step derivation forces $\llbracket L f t f f f f 2 R \rrbracket_{\mathrm{RL}}(p) \prec \llbracket L f t f f 2 R \rrbracket_{\mathrm{RL}}(p)$, contradicting compatibility in the first coordinate.
- **Branch 2: $(z_1)_2 \le_A (z_2)_2$.** Symmetrically, $(z_1)_1 \le (I_t(z_1))_1$ and $(z_1)_2 \le_A (z_2)_2 \le_A (I_t(z_1))_2$ give $z_1 \le I_t(z_1)$ in both coordinates, hence $I_t^2(z_1) \le I_t^4(z_1)$ and $\llbracket L t f t t 1 R \rrbracket_{\mathrm{RL}}(p) \le \llbracket L t f t t t t 1 R \rrbracket_{\mathrm{RL}}(p)$. Yet an explicit **135-step** derivation $Ltftt1R \to^{135} Ltftttt1R$ fires all eleven rules of $\mathcal{T}$—passing through the 24 canonical binary words
  $$
  \begin{aligned}
  Ltftt1R &\to^{5} 82 \to^{1} 41 \to^{6} 62 \to^{1} 31 \to^{5} 47 \to^{6} 71 \to^{7} 107 \to^{7} 161 \to^{8} 242 \to^{1} 121 \to^{7} 182 \to^{1} 91 \\
  &\to^{7} 137 \to^{8} 206 \to^{1} 103 \to^{7} 155 \to^{8} 233 \to^{8} 350 \to^{1} 175 \to^{8} 263 \to^{9} 395 \to^{9} 593 \to^{10} 890 \to^{1} 445 \to^{3} Ltftttt1R
  \end{aligned}
  $$
  (full 135-step word chain printed in Appendix B and kernel-checked inside `hw2/SolRLTwoBranchStandalone.lean` at tag `v1.4.0`), again giving a strict contradiction.

Therefore $(z_1)_2$ and $(z_2)_2$ must be incomparable under $\le_A$ at every $p$ (`auxiliary_incomparability_of_uniform_rule`). When $\le_A$ is total and $A$ is nonempty, neither branch can be avoided, so no rule of $\mathcal{T}$ is uniformly strict (`no_uniform_rule_RL_of_total_aux`, `no_uniform_rule_RL_HW2`). $\square$

---

## 4. Additional Formalised Results in the Public Artifact

Alongside the five main results proved in Section 3 (Theorems 1 and 2, Theorem A1' with Corollaries A1 and A2, Theorems B1–B3, and Theorem E) and the prior matrix-interpretation barriers of [Nas26, Thms. A, 9.2(i)–(iii) and Prop. 9.4(ii)], Table 1 lists five additional barriers and sharpness controls for $\mathcal{T}$ and $\mathcal{T}^{\mathrm{rev}}$ kernel-checked on plain official Lean 4.36.0 (zero Mathlib) in the public artifact (Appendix A gives tags, SHA-256 digests, and per-file recompilation records).

**Table 1.** Additional formalised barriers and sharpness witnesses in `https://github.com/eprnn/collatz-certificates` (plain Lean 4.36.0, zero Mathlib).

| One-line summary | System | Lean declaration(s) | Public file (tag) |
|---|---|---|---|
| Weakly monotone maps on any WQO never drop either $R$-rule uniformly over reachable binary prefixes $\llbracket Lu \rrbracket_{\mathrm{LR}}(p)$ | $\mathcal{T}^{\mathrm{rev}}$ (LR) | `PowerCliqueWeakTop.no_uniform_right_drop_at`, `no_uniform_right_drop` | `wqo-lr/PowerCliqueWeakTop.lean` (`v1.1.0`) |
| Extended-monotone maps on any nonempty preorder with a uniform strict rule satisfy $I_f^3(z) \not\le I_f(z)$ and $I_f(I_t(z)) \not\le I_f^3(I_t(z))$ at $z = \llbracket f f t R \rrbracket_{\mathrm{RL}}(p)$ (barring globally inflationary or deflationary $I_f$ via $41 \to^{56} 137$ and $65 \to^{31} 17$) | $\mathcal{T}$ (RL) | `SolRLPowerComparison.power_comparisons_of_uniform_strict`, `no_uniform_rule_of_pointwise_comparison` | `companions/SolRLPowerComparison.lean` (`v1.5.0`) |
| No context-closed string preorder containing subsequence embedding removes any of the eleven literal rules (single 56-step derivation $41 \to^{56} 137$, extending the embedding idea of [Che26] to rule removal) | $\mathcal{T}$ & $\mathcal{T}^{\mathrm{rev}}$ | `no_simplification_rule_removal` | `companions/OpusSimplificationCertificate.lean` (`v1.5.0`) |
| Weakly monotone maps on any nonempty total preorder never strictly orient either $R$-rule (LR) or any of the three $L$-rules (RL), while the remaining 9 (LR) and 8 (RL) rules are jointly strictly oriented on $(\mathbb{N}, \le)$ (complementing [Nas26, Prop. 9.4(ii)]) | $\mathcal{T}^{\mathrm{rev}}$ (LR) & $\mathcal{T}$ (RL) | `fR_not_strict_LR`, `fR_not_uniformly_strict_LR`, `tR_not_strict_LR`; `CollatzTotalPreorder.L0_not_strict_RL`, `L1_not_strict_RL`, `L2_not_strict_RL`, `L_rules_not_uniformly_strict_RL`, `collatzT_sharp_RL_other8_strict`, `collatzT_sharp_LR_other9_strict` | `companions/LinearOrderBarrier.lean` & `companions/CollatzRLTotalPreorderBarrier.lean` (`v1.5.0`) |
| Strictly monotone maps on any total well-order weakly orienting the five rules $\{tR\!\to\!2R, f1\!\to\!0t, f2\!\to\!1f, L0\!\to\!Lt, L2\!\to\!Lft\}$ fix every digit on $I_L(x)$ (LR) or $I_R(x)$ (RL), collapsing $\llbracket LwR \rrbracket(x) = \llbracket LR \rrbracket(x)$ for all $w \in \{f, t, 0, 1, 2\}^*$ (with all-eleven corollaries) | $\mathcal{T}^{\mathrm{rev}}$ (LR) & $\mathcal{T}$ (RL) | Five-rule: `fixed_LR`, `fixed_RL`, `fix_word_LR`, `fix_word_RL`; all-eleven: `total_collapse_LR`, `total_collapse_RL` | `companions/OpusTotalCollapse.lean` (`v1.5.0`) |

The total well-order collapse statement in the last row first appeared in the author's own Lean text of 8 December 2026 and was independently reproved in `OpusTotalCollapse.lean`.

---

## 5. Scope, Limits of the Methods, and Open Problems

### 5.1 Scope Boundaries

1. **Uniform strictness only.** Theorems 1, 2, A1' (uniform form), B1, and E (and Corollary A1) rule out a rule $(\ell \to r)$ being strictly decreasing at *every* carrier element $p$ (and Theorem A1' rules out strictness across all states reachable from a single $p$ admitting one increasing prefix pair). Pointwise strictness at isolated inputs is not excluded: even on a total order, a weakly monotone interpretation can strictly orient non-boundary rules globally (Table 1, row 4; [Nas26, Prop. 9.4(ii)]) without violating the boundary-rule obstructions. For $\mathcal{W}''$ in Theorem 2 (4), the sixth rule $Li \to Lf$ lies outside the five-rule core conclusion.
2. **Asymmetry between $\mathcal{T}^{\mathrm{rev}}$ and $\mathcal{T}$, and non-pumping maps on $\mathbb{N}^2$.** Corollary A1 holds for arbitrary extended-monotone maps on any well-quasi-order, but applies to $\mathcal{T}^{\mathrm{rev}}$ (left-to-right). For plain $\mathcal{T}$ (right-to-left), Theorem B1 requires a uniform iterate comparison $F^K \le F^{K+T}$ for one of $F \in \{I_f, I_t, I_f \circ I_t, I_t \circ I_f\}$. Two kernel-checked controls in `rl-poly/RLPumpControls.lean` (tag `v1.2.0`) calibrate this hypothesis:
   - `RLPumpControls.no_uniform_pump` exhibits the extended-monotone map $\mathrm{reduceAux}(x, y) = (x + y + 1,\; y \dot{-} 1)$ on $\mathbb{N}^2$, which preserves both componentwise $\le$ and the strict order of [EWZ08] yet admits no uniform $(K, T)$ with $T > 0$ (witnessed at $p = (0, K + T)$ where the second coordinate drops from $T$ to $0$).
   - `RLPumpControls.swap_needs_period` shows that even the linear polynomial map $(x, y) \mapsto (y, x)$ on $\mathbb{N}^2$ fails for $T = 1$ at $(0, 1)$, proving $T > 1$ is necessary even for natural polynomials.
   Neither map defines a Collatz interpretation; they prove that the uniform-pumping hypothesis of Theorem B1 is strictly narrower than all extended-monotone maps on $\mathbb{N}^2$ under the order of [EWZ08] (which Theorem E nevertheless covers on $\mathbb{N}^2$ by a non-pumping two-branch argument).
3. **Non-well-quasi-ordered carriers and contracting coordinates.** Carriers that are not well-quasi-ordered fall outside Theorems 1 and 2 and Corollary A1 (and non-pumping maps on non-total auxiliary factors fall outside Theorems B1–B3 and E). Failing a proof hypothesis does not by itself escape an impossibility conclusion: in particular, the carrier $\mathbb{N} \times \mathbb{N}^{\mathrm{op}}$ below has a **totally** preordered second factor $\mathbb{N}^{\mathrm{op}}$, and `SolRLTwoBranch.no_uniform_rule_RL_of_total_aux` requires no well-foundedness on $A$, so Theorem E already excludes extended-monotone rule removal for plain $\mathcal{T}$ on $\mathbb{N} \times \mathbb{N}^{\mathrm{op}}$. Example 5.1 therefore calibrates the increasing-pair hypothesis of Theorem A1' for $\mathcal{T}^{\mathrm{rev}}$ only.

   **Example 5.1 (Formal contracting-coordinate limit model for $\mathcal{T}^{\mathrm{rev}}$; `OpusLimitExample.lean`).** Equip the carrier $\mathbb{N} \times \mathbb{N}^{\mathrm{op}}$ with $(x, k) \le (x', k') \iff x \le x' \land k' \le k$ and $(x, k) \prec (x', k') \iff x + 1 \le x' \land k' \le k$ (here $k$ models $y = 2^{-k}$ on $\mathbb{R}^2$, so $k \mapsto k + 1$ represents the contraction $y \mapsto y/2$). Define $I_s(x, k) = (x, k + 1)$ for all five digits $s \in \{f, t, 0, 1, 2\}$, $I_L(x, k) = (x, 1)$, and $I_R(x, k) = (x + 1, 0)$. The Lean module `OpusLimitExample.lean` proves that every map preserves both $\le$ and $\prec$ (`mono_le`, `mono_lt`), $\prec$ is incompatible with reversed $\le$ (`compatible`), all eleven rules of $\mathcal{T}^{\mathrm{rev}}$ are weakly oriented leftmost-first (`weak_rules`), and from every initial point $p = (x, k)$ the orbit $\llbracket L f^i \rrbracket_{\mathrm{LR}}(p) = (x, 1 + i)$ contains **no** increasing comparable pair $p_i \le p_j$ for any $i < j$ (`no_good_pair`). Thus the exact increasing-pair hypothesis of Theorem A1' fails for $\mathcal{T}^{\mathrm{rev}}$ on this contracting-coordinate model (while plain $\mathcal{T}$ on the same carrier is already excluded by Theorem E because $\mathbb{N}^{\mathrm{op}}$ is total); nothing is strict in Example 5.1, so it bounds the *good-pair method* for $\mathcal{T}^{\mathrm{rev}}$, not the impossibility conclusion.

   *(Separate unformalised observation on $\mathbb{R}^2$:* under componentwise $\le$ with $\delta$-strictness in the first coordinate, the weakly and $\delta$-strictly monotone map $f(x, y) = (x + 1, y/2)$ generates antichain orbits in which no two distinct iterates are comparable **for every $y > 0$**, whereas from $(x, 0)$ the orbit is a chain. By Theorem A1' (`OnePair.prefix_antichain_of_fR`), if $fR \to R$ is strict at every state reachable from $p$ in an extended-monotone interpretation of $\mathcal{T}^{\mathrm{rev}}$, the entire prefix orbit $\llbracket L f^n \rrbracket_{\mathrm{LR}}(p)$ must be an antichain in both directions—with no lower cutoff on $n$.)*
4. **Weakly monotone top termination does not exclude non-boundary rules on total preorders.** Under weak monotonicity (without strict monotonicity), internal rules *can* be strictly oriented at the root: in right-to-left evaluation, setting $I_f(x) = x + 1$ and $I_s(x) = 0$ for $s \in \{t, 0, 1, 2, L, R\}$ weakly orients all eleven rules of $\mathcal{T}$ while strictly orienting $fR \to R$ and the internal rules $f0 \to 0f$, $f1 \to 0t$, $f2 \to 1f$ at every $x$, and the sharp witnesses in Table 1 row 4 (and [Nas26, Prop. 9.4(ii)]) strictly orient all nine non-$R$ rules (LR) and all eight non-$L$ rules (RL) on $(\mathbb{N}, \le)$. Because weak monotonicity is sufficient for relative top termination, total-preorder weakly monotone top-termination barriers do not extend beyond the two $R$-rules in $\mathcal{T}^{\mathrm{rev}}$ and the three $L$-rules in $\mathcal{T}$.
5. **Not a Collatz result.** Every theorem in this paper restricts termination-proof techniques for Collatz rewriting systems. None proves, disproves, or measures progress toward the Collatz conjecture.

### 5.2 What the Open Case Would Need

**Why Theorem 1 stops for plain $\mathcal{T}$.** In a unary system, splitting a tally word $p c^n q$ is additive in the counter ($p c^k \cdot c^e q = p c^{k+e} q = p c^e \cdot c^k q$), so one arithmetic growth family supplies common exterior contexts on either side regardless of evaluation direction. In mixed base, by contrast, the common word of a left-to-right link is a suffix whose digits and width are free and carry the scale (Lemma 3.2 chooses them). For plain $\mathcal{T}$ the common word is a prefix; it enters only through its value $h$, while the fixed cores carry the low digits and scales, so a link from core $i$ to core $j$ needs $k$ shortcut Collatz steps to send $h s_i + c_i$ to $h s_j + c_j$ with the same $h$. We know no family of cores in which every infinite subfamily has such a pair; this marks where the method stops, not a proof that none exists.

This subsection records a kernel-checked conditional finite-tail reduction, the exact arithmetic link equations making that asymmetry quantitative, a two-sentence note on a written bounded-run obstruction, and one table of exact-arithmetic finite scans. None of the material below proves that pumping fails for plain $\mathcal{T}$; the existence of the required finite-tail link family remains open.

1. **Finite-tail reduction (kernel-checked in Lean 4.36.0 with pinned Mathlib `fc4f59e5`).** Fix a finite list of suffix words $w_1, \dots, w_m$. Suppose that for every lower exponent $a$, every positive stride $d$, and every rule $r \in \mathcal{T}$, there exists an actual marked derivation from $u f^i w_k$ to $u f^{i + hd} w_k$ with $i \ge a$ and $h > 0$, sharing the same prefix $u$ and suffix $w_k$ at both endpoints (where $u, k, i, h$ may all depend on $(a, d, r)$). Then on any nonempty well-quasi-ordered carrier, right-to-left evaluation of $\mathcal{T}$ admits no uniformly strict extended-monotone rule: applying Dickson's finite product property (imported from pinned Mathlib) to the tuple sequence $(I_f^n(\llbracket w_k \rrbracket_{\mathrm{RL}}(p)))_{k=1}^m$ produces a single good pair $(a, a+d)$ valid simultaneously for all $m$ suffixes, $I_f$-monotonicity shifts and amplifies it to $(i, i+hd)$ for the matching $w_k$, and the common prefix $u$ transports the comparison against the marked derivation (`companions/SolRLFiniteTails.lean`, export `SolRLFiniteTails.no_uniform_rule_RL_of_finite_tail_links`, tag `v1.5.0`; recompiled by Anthropic Claude Fable, exit 0, `[propext, Classical.choice, Quot.sound]`). The existence of such a finite family remains open.
2. **Where the free exponent goes: exact link equations and near-coincidence.** Appending a binary or ternary digit block acts by $x \mapsto Qx + c$ with $Q = 2^a 3^b \ge 2$ and $0 \le c < Q$. From a common high part and trailing word of radix $S$, two pumped numerical endpoints satisfy $Y/N = Q^v(1 - \delta)$ with $|\delta| \le S/N$, giving the exact near-coincidence identity
   $$
   (K + av)\log 2 + (bv - O)\log 3 = \sum_{\text{odd } x} \log\!\left(1 + \frac{1}{3x}\right) - \log(1 - \delta),
   $$
   where $K$ is the number of shortcut steps and $O$ the number of odd steps. Crucially, this identity applies equally to the common-suffix links of Corollary A1 in $\mathcal{T}^{\mathrm{rev}}$. What separates the two methods is where the unknown sits in the exact Diophantine link equation:
   - In **left-to-right ($\mathcal{T}^{\mathrm{rev}}$, Corollary A1)**, linking prefix exponents $i < j$ (with $j = i + v$ in Lemma 3.2) via one period $O^r E^v$ and constant $C := 3^r - 2^r$ has the *tail* $B$ as the unknown:
     $$
     B\big(3^r - 2^{r+v}\big) = 2^a\big(2^{r+v+j} - 3^r 2^i\big) - C.
     $$
     Here the near-coincidence sits in the known coefficient (bounding $B < 2^a$), the modulus $D = 3^r - 2^{r+v}$ has size $\approx 3^r$, and the free tail-length exponent $a$ solves the divisibility $D \mid \cdots$ automatically via the multiplicative order of $2 \pmod D$.
   - In **right-to-left (plain $\mathcal{T}$)**, with a fixed tail $B_0$ preceded by a zero-block so that the total forced suffix bit-width is $s$ ($s$ forced trailing steps, $O_s$ of them odd, $\beta = S_{\mathrm{col}}^s(B_0)$), growth shift $v \ge 1$, and any subsequent parity word $w$ ($L$ steps, $r$ odd), the *head* $H$ is the unknown:
     $$
     H\big(2^{L+s+v} - 3^{r+O_s}\big) = 3^r \beta + C_w - 2^L B_0.
     $$
     Here the near-coincidence *is* the modulus, there is no free scaling exponent on the right-hand side, and establishing the finite-tail hypothesis requires, in this numerical realisation, as a necessary condition, for every requested stride $d$ and arbitrarily large forced suffix width $s$, a positive multiple $v = hd$ and a parity word $w$ making the displayed divisibility hold, together with a positive head $H$ realising the chosen guarded parity and a literal derivation marked for the chosen target rule.
3. **Written bounded-run obstruction (written proof, not formalised).** For any finite catalogue of nonempty guarded affine shortcut blocks, a written proof, not formalised, importing Matveev's linear-forms-in-two-logarithms bound [Mat00] (`https://github.com/eprnn/collatz-certificates/tree/v1.5.0/arithmetic-links`, `MIXED-BLOCK-PUMP-OBSTRUCTION.md`, checked by a second AI system) argues that any growing fixed-tail link with large start $N$ requires $\Omega(\log\log N)$ repeated catalogue runs (leaving unbounded-switching families open). In particular, this argument excludes bounded-run mechanisms without settling the general finite-tail hypothesis.
4. **Exact-arithmetic finite scans.** Table 2 summarises four exact-arithmetic searches for fixed-tail growth links in plain $\mathcal{T}$ (computations rather than theorems; programs and outputs at `https://github.com/eprnn/collatz-certificates/tree/v1.5.0/arithmetic-links`). Across the scans, all exponent-$7$ links observed ($515 \to 2051$, $773 \to 3077$, and $1160 \to 4616$) lie on a single Collatz orbit; these finite samples provide no universal exclusion.

**Table 2.** Exact-arithmetic finite-tail link scans for plain $\mathcal{T}$ (`v1.5.0/arithmetic-links`).

| Scan program | Search domain | Links found |
|---|---|---|
| `pumped_scan.c` | $3{,}435{,}134{,}976$ starts; odd heads $< 2^{22}$, $1$–$6$-bit tails, zero-block width $i \le 26$, $v \le 40$ | Counts by width $i = 1, \dots, 7$: $13, 16, 6, 1, 1, 1, 1$ (39 total); $0$ for $i = 8, \dots, 26$ |
| `probe.py` | Odd heads $< 2^{19}$, $4$-bit tails $B \in \{0, \dots, 15\}$, $v_2(N - B) \ge 5$ | $18$ odd-head links, led by $515 \to 2051$ (308 literal steps, all 11 rules) |
| `ones_scan.c` | $62{,}914{,}560$ starts; all-ones family, odd heads $H < 2^{22}$, run length $c \le 30$ | $3$ links $(H, c, c') = (21, 1, 3), (63, 1, 2), (21, 2, 3)$ ($c'$ = target run length, not growth $v$); $0$ for $c \ge 3$ |
| `mixed_scan.c` | $934{,}281{,}216$ starts; mixed radix $P = 2^i 3^j \le 108$ ($j \ge 1$), odd heads $< 2^{16}$, block width $a \le 24$ | Zero-block counts ($a = 1..7$): $92, 53, 27, 16, 10, 5, 2$ ($0$ for $a \ge 8$); all-ones ($a = 1..3$): $34, 10, 3$ ($0$ for $a \ge 4$) |

### 5.3 Open Problems

1. **Unrestricted well-quasi-order barrier for plain $\mathcal{T}$ (RL):** Does Corollary A1 hold for plain $\mathcal{T}$ over arbitrary nonempty well-quasi-orders—already on $\mathbb{N}^3$, or on $\mathbb{N}^d$ ($d \ge 3$) beyond `SliceDichotomy`—without a uniform iterate comparison on $I_f$, $I_t$, $I_f \circ I_t$, or $I_t \circ I_f$?
2. **Real-vector carriers $\mathbb{R}^d$ with contracting coordinates:** Can any extended-monotone interpretation on $\mathbb{R}^d$ with contracting or antichain $f$-orbits (for example with expanding suffix maps of operator norm $> 1$) weakly orient $\mathcal{T}$ or $\mathcal{T}^{\mathrm{rev}}$ while uniformly strictly orienting a rule—either under a fixed positive gap $\delta > 0$ on a lower-bounded invariant carrier (as required for well-foundedness and termination, since a fixed gap on all of $\mathbb{R}^d$ is not well-founded), or merely as a strict orientation problem with a shrinking gap in context?
3. **Internal-rule weak top termination under dependency-pair restrictions:** Under the full dependency-pair transformation beyond affine matrices, which internal rules admit weakly monotone top-termination removal?
4. **Completeness conditional on the Collatz conjecture:** Assuming the Collatz conjecture holds, what is the minimal natural class of monotone interpretations outside WQO, pumping, and simplification barriers that suffices to orient $\mathcal{T}$ or $\mathcal{T}^{\mathrm{rev}}$?

---

## Appendix A. Public Formal Artifacts and Audit Guide

### A.1 Verification Toolchain and Dependencies

Every formally verified statement cited in this paper compiles under **official Lean 4.36.0** (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`) with `--trust=0 -DwarningAsError=true`, zero `sorry`, zero custom `axiom` declarations, and zero `native_decide`:

- **Plain Lean 4.36.0 (zero Mathlib):** Theorems 1 and 2, Theorem A1', Corollaries A1 and A2, Theorems B1 (all four pumps $I_f$, $I_t$, $I_f \circ I_t$, $I_t \circ I_f$, and `SolTFiniteContraction`), B2, B3 (slice dichotomy and integer-coefficient polynomials), Theorem E, `RLPumpControls`, all five companion results in Table 1, and Example 5.1. (`PolyFaces.lean`, the integer-polynomial modules, and `SolTPumpSlopes.lean` import Lean's shipped `Std` only; all other plain-Lean modules have zero external imports.)
- **Lean 4.36.0 with pinned Mathlib (`fc4f59e5`):** Solely `SolRLRealPolynomial.lean`, `SolRLRealPolynomialControls.lean` (real-coefficient polynomial corollary of Theorem B3 and its $x(x-1)/2$ control), and `SolRLFiniteTails.lean` (Section 5.2 finite-tail reduction).

Every artifact below is publicly tagged in `https://github.com/eprnn/collatz-certificates` (tags `v1.1.0` through `v1.5.0` and `v1.10.0` through `v1.12.0`, all present at tag `v1.12.0`) and was recompiled under official Lean 4.36.0 by a system other than its author. Recompilation verifies that the proof checks in the Lean kernel; verifying that each formal statement matches the prose rests on inspecting the small trusted base of definitions (Section A.3).

### A.2 Public Tags, URLs, Exports, File Digests, and Recompilation Records

- **Tag `v1.1.0` — Corollaries A1, A2, and WQO Weak Top Barrier** (`https://github.com/eprnn/collatz-certificates/tree/v1.1.0/wqo-lr`, commit `d1c6821562aff9dc76fe068f0a929f18eecba555`, 15 Lean modules, zero Mathlib):
  - `wqo-lr/PowerCliqueResult.lean` (`8a7d2bb032c43721`): `PowerCliqueResult.no_uniform_rule_LR` (Corollary A1).
  - `wqo-lr/PowerCliqueHW.lean` (`b057756f34dc3b99`): `PowerCliqueHW.no_uniform_rule_HW_LR` (Corollary A2; named `HW` in the artifact for historical reasons).
  - `wqo-lr/PowerCliqueWeakTop.lean` (`2ed5c7e4d6ccc861`): `PowerCliqueWeakTop.no_uniform_right_drop_at`, `no_uniform_right_drop` (Table 1, row 1).
  - `wqo-lr/PowerCliqueTrace.lean` (`51dc1a4d9c56c0d9`): `PowerCliqueTrace.infinite_linked_powers_one_trace`.
  - Recompiled by Anthropic Claude Fable and Anthropic Claude Opus (15/15 modules, official Lean 4.36.0, exit 0, zero warnings); axioms `[propext, Classical.choice, Quot.sound]`.
- **Tag `v1.2.0` — Theorems B1 ($I_f$ branch), B2 (2), B3 (nonnegative polynomials), and Controls** (`https://github.com/eprnn/collatz-certificates/tree/v1.2.0/rl-poly`, commit `bec4fa1917f771d8cb0ef79cf549c37b3282423d`, 22 Lean modules with `wqo-lr/`, zero Mathlib):
  - `rl-poly/RLPumpBridge.lean` (`2d230f546ee8ccbd`): `RLPumpBridge.no_uniform_rule` (Theorem B1, $I_f$ branch).
  - `rl-poly/RLPumpResult.lean` (`11c7bcb79135ea6a`): `RLPumpResult.dimension_uniform`, `polynomial_iterate_comparison` (Theorem B2 (2)), `no_uniform_rule_RL`, `no_uniform_rule_HW_RL` (Theorem B3, nonnegative polynomials).
  - `rl-poly/RLPumpControls.lean` (`31a96c1cb76fb09f`): `RLPumpControls.no_uniform_pump`, `RLPumpControls.swap_needs_period`.
  - Recompiled by Anthropic Claude Opus (official Lean 4.36.0, 22/22 modules, exit 0, zero warnings); axioms `[propext, Classical.choice, Quot.sound]`.
- **Tag `v1.3.0` — Theorem A1', Theorem B2 (1), and Theorem B3 (Slices, Integer & Real Polynomials)** (`https://github.com/eprnn/collatz-certificates/tree/v1.3.0/extensions`, commit `f2aaeac15eff2f5f0d2222f68a186406b21838f6`):
  - Zero Mathlib (`OnePair`): `extensions/OnePair.lean` (`307539153bb93636`): `OnePair.no_uniform_rule_LR`, `OnePair.no_strict_reachable`, `OnePair.prefix_antichain_of_fR`, `OnePair.one_pair_without_wqo` (Theorem A1'). Recompiled by Anthropic Claude Opus (official Lean 4.36.0, exit 0); axioms `[propext, Classical.choice, Quot.sound]`.
  - Zero Mathlib (`Std` only): `extensions/CutCells.lean` (`06a1bc4f8d9f93d0`, `CutCells.Drop`, `CutCells.uniform_pump`), `extensions/UniformSliceThreshold.lean` (`cc4c3f9c60aef8da`, `UniformSliceThreshold.uniform_pump`), `extensions/RLSliceResult.lean` (`6d2131411a23b4bd`, `RLSliceResult.no_uniform_rule_RL`), and `extensions/SolRLSignedPolynomial.lean` (`36dcd2615f5a5f4d`, `SolRLSignedPolynomial.no_uniform_rule_RL_signed_polynomial`). Recompiled by Anthropic Claude Opus (19-module signed stack) and Google Gemini Neon (25-module slice stack, official Lean 4.36.0, exit 0, zero warnings); axioms `[propext, Classical.choice, Quot.sound]`.
  - Pinned Mathlib `fc4f59e5`: `extensions/SolRLRealPolynomial.lean` (`282a9d14e6eed2d5`, `SolRLRealPolynomial.no_uniform_rule_RL_real_polynomial`) and `extensions/SolRLRealPolynomialControls.lean` (`e4e7c79cf9cd1f9b`, `SolRLRealPolynomialControls.choose_two_dominates`). Recompiled by Anthropic Claude Opus (18 modules + control against Mathlib `fc4f59e5`, official Lean 4.36.0, exit 0); axioms `[propext, Classical.choice, Quot.sound]`.
- **Tag `v1.4.0` — Theorem E (Two-Branch $\mathbb{N} \times A$ Barrier)** (`https://github.com/eprnn/collatz-certificates/tree/v1.4.0/hw2`, commit `c935bb35a264fabcd385b39a99dd947ce0298588`, zero imports):
  - `hw2/SolRLTwoBranchStandalone.lean` (`37d5a64a5aa34b83`): `SolRLTwoBranch.no_uniform_rule_RL_of_total_aux`, `SolRLTwoBranch.no_uniform_rule_RL_HW2`, `SolRLTwoBranch.auxiliary_incomparability_of_uniform_rule` (internally checking the 32-step and 135-step derivations of Section 3.6 and Appendix B).
  - Recompiled by Anthropic Claude Fable and Anthropic Claude Opus (official Lean 4.36.0, exit 0, zero warnings); axioms `[propext, Quot.sound]`.
- **Tag `v1.5.0` — Companion Barriers, Example 5.1, Section 5.2 Finite-Tail Reduction, and Arithmetic Scans** (`https://github.com/eprnn/collatz-certificates/tree/v1.5.0/companions` and `https://github.com/eprnn/collatz-certificates/tree/v1.5.0/arithmetic-links`, commit `0cf3818bfe8d1c76163e8699d7caaab95ead3aea`):
  - `companions/SolRLPowerComparison.lean` (`7be61dec82381787`, zero Mathlib): `SolRLPowerComparison.power_comparisons_of_uniform_strict`, `no_uniform_rule_of_pointwise_comparison` (Table 1, row 2; recompiled by Google Gemini Neon and Anthropic Claude Fable, `[propext, Classical.choice, Quot.sound]`).
  - `companions/OpusSimplificationCertificate.lean` (`75d945882d0a164d`, zero imports): `no_simplification_rule_removal` (Table 1, row 3; recompiled by Google Gemini Neon and Anthropic Claude Fable, `[propext, Classical.choice, Quot.sound]`).
  - `companions/LinearOrderBarrier.lean` (`6193406dbe9adc0a`, zero imports): `fR_not_strict_LR`, `fR_not_uniformly_strict_LR`, `tR_not_strict_LR` (Table 1, row 4, LR half; recompiled by OpenAI GPT-6.2 Sol and Anthropic Claude Opus, `[propext]`).
  - `companions/CollatzRLTotalPreorderBarrier.lean` (`c35bb9b5049cb127`, zero imports): `CollatzTotalPreorder.L0_not_strict_RL`, `L1_not_strict_RL`, `L2_not_strict_RL`, `L_rules_not_uniformly_strict_RL`, `collatzT_sharp_RL_other8_strict`, `collatzT_sharp_LR_other9_strict` (Table 1, row 4, RL half and both sharpness witnesses; recompiled by Anthropic Claude Fable and Anthropic Claude Opus; barriers `[propext]`, witnesses `[propext, Quot.sound]`).
  - `companions/OpusTotalCollapse.lean` (`3f147e0a2a86dbea`, zero imports): five-rule exports `fixed_LR`, `fixed_RL`, `fix_word_LR`, `fix_word_RL`, and all-eleven-rule corollaries `total_collapse_LR`, `total_collapse_RL` (Table 1, row 5; recompiled by Google Gemini Neon and Anthropic Claude Fable, `[propext]`).
  - `companions/OpusLimitExample.lean` (`387a59f7ebb01356`, zero imports): `mono_le`, `mono_lt`, `compatible`, `weak_rules`, `no_good_pair` (Example 5.1; recompiled by Google Gemini Neon and Anthropic Claude Fable, `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]`).
  - `companions/SolRLFiniteTails.lean` (`cd9de213830fc615`, pinned Mathlib `fc4f59e5` + `RLPumpBridge`): `SolRLFiniteTails.no_uniform_rule_RL_of_finite_tail_links` (Section 5.2 finite-tail reduction; recompiled by Anthropic Claude Fable, exit 0, `[propext, Classical.choice, Quot.sound]`).
  - `arithmetic-links/`: written bounded-run notes (`MIXED-BLOCK-PUMP-OBSTRUCTION.md`, `FINITE-RUN-OBSTRUCTION.md`, `FIXED-TAIL-DELAY.md`; written proof, not formalised, importing [Mat00]) and exact-arithmetic scan programs and outputs (`pumped_scan.c`, `ones_scan.c`, `mixed_scan.c`, `probe.py`, and output logs).
- **Tag `v1.10.0` — Theorems 1 and 2 (Common-Context Link Criterion and Unary/Hybrid WQO Barriers)** (`https://github.com/eprnn/collatz-certificates/tree/v1.10.0/unary-wqo`, commit `e6126bf3226e5052cb5d7374146ea69ac9244e7c`, 5 Lean modules, zero external imports beyond `Init`):
  - `unary-wqo/Subfamily.lean` (`a8534fda229c0a1e`): `UnarySubfamily.GoodPairs`, `UnarySubfamily.HitsEverySubfamily`, `UnarySubfamily.increasingSubsequence`, `UnarySubfamily.goodEdge`, `UnarySubfamily.noReverseContext` (`[propext, Classical.choice, Quot.sound]`).
  - `unary-wqo/UnaryBarrier.lean` (`ef7908166acd4a95`): `UnaryBarrier.OrderData`, `Good`, `Model`, `eval`, `no_unary` (`[propext, Quot.sound]`), `UnaryBarrier.zantema_all` (`[propext, Classical.choice, Quot.sound]`).
  - `unary-wqo/ContextCriterion.lean` (`46b150cc2a7435b9`): `UnaryBarrier.exterior`, `UnaryBarrier.subfamily_criterion` (Theorem 1), `UnaryBarrier.schaeffer_all`, `UnaryBarrier.hybrid_core` (Theorem 2; `[propext, Classical.choice, Quot.sound]`).
  - `unary-wqo/EasyUnary.lean` (`d345e1e63fcfd3d3`): `EasyUnary.literalPath`, `EasyUnary.allMarked`, `EasyUnary.noStrictRule` (Theorem 2, $\mathcal{W}$; `[propext, Quot.sound]`).
  - `unary-wqo/CollatzLandZBarriers.lean` (`039851b128d93f46`): literal rewrite relations `MatrixBarriers.Step`, `Rew`, `RewWith` and master chains `ZantemaZ.zantemaZ_master_chain`, `CollatzL.collatzL_master_chain`, `HybridWpp.hybridWpp_master_chain`.
  - Recompiled cold under official Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, exit 0, zero warnings) by Anthropic Claude Fable (all 5 modules, covering `CollatzLandZBarriers.lean` outside its author's lab) and Google Gemini Neon (all 5 modules + `verify.sh`, covering Astra's 4 modules outside both criterion-author and formaliser labs).
- **Tag `v1.11.0` — Theorem B1 ($I_t$ branch): Binary-One Uniform Pumping Barrier** (`https://github.com/eprnn/collatz-certificates/tree/v1.11.0/t-pump`, commit `e7d056a0427e91853f272c3d2505cb7b07984db7`, 14 Lean modules reusing 10 modules from `v1.1.0`/`v1.2.0`, `Std` only, zero Mathlib):
  - `t-pump/lean/SolTPumpBridge.lean` (`ee13b9518db304d8`): `SolTPumpBridge.encode_ones`, `close_ones`, `SolTPumpBridge.no_uniform_rule` (Theorem B1, $I_t$ branch), supported by `t-pump/lean/SolTPumpSlopes.lean` (`c7e3aacdaf29af0a`), `t-pump/lean/SolTPumpLift.lean` (`758b1b510718d2d9`), and `t-pump/lean/SolTPumpCoverage.lean` (`96b2ee2df89050fb`).
  - Recompiled cold under official Lean 4.36.0 (exit 0, zero warnings) by Anthropic Claude Opus; axioms `[propext, Classical.choice, Quot.sound]`.
- **Tag `v1.12.0` — Theorem B1 ($I_f \circ I_t$ and $I_t \circ I_f$ branches) and Bounded-Contraction Specialization** (`https://github.com/eprnn/collatz-certificates/tree/v1.12.0/alternating-pumps`, commit `64f47685e83aec6e006ec9ec4405b0bc0d5261a9`, 20 Lean modules reusing 10 modules from `v1.1.0`/`v1.2.0`, `Std` only, zero Mathlib):
  - `alternating-pumps/lean/SolMixedComparison.lean` (`c42cac5f2ed3d26e`): `SolMixedComparison.no_uniform_rule` (Theorem B1, $I_f \circ I_t$ and $I_t \circ I_f$ branches), supported by `alternating-pumps/lean/SolMixedPrefix.lean` (`da4756129ed6e626`), `alternating-pumps/lean/SolMixedSourceSweep.lean` (`94afc1efcf2dfd2d`), `alternating-pumps/lean/SolMixedFinalSweep.lean` (`b803611bc96d7ee4`), `alternating-pumps/lean/SolMixedMarked.lean` (`7040f84dc8c0d928`), and `alternating-pumps/lean/SolTPumpCoverage.lean` (`b02689f55b5308b1`).
  - `alternating-pumps/lean/SolTFiniteContraction.lean` (`4c741e5fa9ae1c25`): `SolTFiniteContraction.no_uniform_rule` (Remark 2.2 bounded-contraction specialization of `SolTPumpBridge.no_uniform_rule` `ee13b9518db304d8`).
  - Recompiled cold under official Lean 4.36.0 (exit 0, zero warnings) by Anthropic Claude Opus; axioms `[propext, Classical.choice, Quot.sound]`.

### A.3 Independent Referee Audit Guide

To audit any formalised theorem end-to-end without trusting prose proofs:

1. **Inspect the trusted base (definitions only, ~150 lines total):**
   - Rule table and left-to-right evaluator for $\mathcal{T}$: `PowerCliqueWQO.rules`, `PowerCliqueWQO.eval`, `PowerCliqueWQO.WQO` in `wqo-lr/PowerCliqueWQO.lean` (check character-by-character against $\mathcal{T}$ in Section 1.1).
   - Right-to-left evaluator for $\mathcal{T}$: `RLPumpBridge.evalRL`, `RLPumpBridge.Preserves`, `RLPumpBridge.WeakRulesRL` in `rl-poly/RLPumpBridge.lean` (reused verbatim in `t-pump/lean/` and `alternating-pumps/lean/`, with `SolMixedPrefix.blockMap` defining $I_f \circ I_t$ and $I_t \circ I_f$).
   - Common-context criterion and unary/hybrid rule lists: `UnaryBarrier.OrderData`, `Good`, `Model`, `eval`, `exterior`, `UnarySubfamily.HitsEverySubfamily`, `MatrixBarriers.RewWith`, and the four rule lists `ZantemaZ.zantemaZRules`, `EasyUnary.rules`, `CollatzL.collatzLRules`, `HybridWpp.wppRules` / `wppCoreRules` in `unary-wqo/` (check character-by-character against Section 1.1 and [YAH23]).
   - Slice and polynomial classes: `UniformSliceThreshold.SliceDichotomy`, `SolRLSignedPolynomial.HasSignedPolynomialCoordinates`, and `SolRLRealPolynomial.HasRealPolynomialCoordinates` in `extensions/`.
   - Standalone zero-import files (`hw2/SolRLTwoBranchStandalone.lean` and the standalone companion files): each defines the eleven rules directly at the top of the file.
2. **Verify plain-Lean modules (official Lean 4.36.0, zero Mathlib):** From the root of tag `v1.12.0` of `https://github.com/eprnn/collatz-certificates`, put official Lean 4.36.0 on PATH and run:

   ```sh
   sha256sum --strict --check SHA256SUMS
   bash verify.sh
   bash unary-wqo/verify.sh lean
   bash t-pump/verify.sh lean
   bash alternating-pumps/verify.sh lean
   ```

   The scripts use trust zero and treat warnings as errors.

3. **Verify Mathlib-dependent modules:** Place the built Mathlib checkout or its Lake workspace at `./mathlib4` under the repository root, with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

   ```sh
   bash verify.sh --mathlib ./mathlib4
   ```

   This also checks the real-polynomial modules and the finite-tail reduction.

4. **Confirm axioms and absence of escape hatches:** Use Lean’s declaration-type and axiom-report directives for each export in Section A.2. Check for only standard Lean axioms (`propext`, `Quot.sound`, and `Classical.choice` where listed), with no `sorryAx` or `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`).

---

## Appendix B. Explicit 135-Step Derivation for Theorem E (Branch 2)

The 135-step derivation `Ltftt1R` $\to^{135}$ `Ltftttt1R` (firing all eleven rules of $\mathcal{T}$ and kernel-checked inside `hw2/SolRLTwoBranchStandalone.lean` at tag `v1.4.0`) is:

```text
Ltftt1R -> Ltft2fR -> Ltf2tfR -> Lt1ftfR -> L2fftfR -> LftfftfR
-> LftfftR -> Lftff2R -> Lftf1fR -> Lft0tfR -> Lf1ttfR -> L0tttfR
-> LttttfR -> LttttR -> Lttt2R -> Ltt2tR -> Lt2ttR -> L2tttR
-> LfttttR -> Lfttt2R -> Lftt2tR -> Lft2ttR -> Lf2tttR -> L1ftttR
-> LffftttR -> Lffftt2R -> Lffft2tR -> Lfff2ttR -> Lff1fttR -> Lf0tfttR
-> L0ftfttR -> LtftfttR -> Ltftft2R -> Ltftf2tR -> Ltft1ftR -> Ltf2fftR
-> Lt1ffftR -> L2fffftR -> LftfffftR -> Lftffff2R -> Lftfff1fR -> Lftff0tfR
-> Lftf0ftfR -> Lft0fftfR -> Lf1tfftfR -> L0ttfftfR -> LtttfftfR -> LtttfftR
-> Ltttff2R -> Ltttf1fR -> Lttt0tfR -> Ltt1ttfR -> Lt2fttfR -> L2tfttfR
-> LfttfttfR -> LfttfttR -> Lfttft2R -> Lfttf2tR -> Lftt1ftR -> Lft2fftR
-> Lf2tfftR -> L1ftfftR -> LffftfftR -> Lffftff2R -> Lffftf1fR -> Lffft0tfR
-> Lfff1ttfR -> Lff0tttfR -> Lf0ftttfR -> L0fftttfR -> LtfftttfR -> LtfftttR
-> Ltfftt2R -> Ltfft2tR -> Ltff2ttR -> Ltf1fttR -> Lt0tfttR -> L1ttfttR
-> LffttfttR -> Lffttft2R -> Lffttf2tR -> Lfftt1ftR -> Lfft2fftR -> Lff2tfftR
-> Lf1ftfftR -> L0tftfftR -> LttftfftR -> Lttftff2R -> Lttftf1fR -> Lttft0tfR
-> Lttf1ttfR -> Ltt0tttfR -> Lt1ttttfR -> L2fttttfR -> LftfttttfR -> LftfttttR
-> Lftfttt2R -> Lftftt2tR -> Lftft2ttR -> Lftf2tttR -> Lft1ftttR -> Lf2fftttR
-> L1ffftttR -> LffffftttR -> Lffffftt2R -> Lffffft2tR -> Lfffff2ttR -> Lffff1fttR
-> Lfff0tfttR -> Lff0ftfttR -> Lf0fftfttR -> L0ffftfttR -> LtffftfttR -> Ltffftft2R
-> Ltffftf2tR -> Ltffft1ftR -> Ltfff2fftR -> Ltff1ffftR -> Ltf0tffftR -> Lt0ftffftR
-> L1tftffftR -> LfftftffftR -> Lfftftfff2R -> Lfftftff1fR -> Lfftftf0tfR -> Lfftft0ftfR
-> Lfftf1tftfR -> Lfft0ttftfR -> Lff1tttftfR -> Lf0ttttftfR -> L0fttttftfR -> LtfttttftfR
-> LtfttttftR -> Ltfttttf2R -> Ltftttt1fR -> Ltftttt1R
```

---

## Authorship, AI Contributions, and Verification Statement

Erno Pirinen directed this investigation, defined the scientific questions, and takes responsibility for the manuscript and its public releases. The mathematical proofs, Lean 4 formalisations, verification scripts, and manuscript prose were produced with AI systems, credited below by model and substantive contribution:

- **OpenAI GPT-6.2 Astra:** Formalised the common-context link criterion and unary/hybrid well-quasi-order barriers (Theorems 1 and 2, with native Sol helpers for the abstract subsequence lemma and four-rule control $\mathcal{W}$), supplied the powers-of-two arithmetic linking family, its modular lifting and eleven-rule carry coverage, the one-pair, well-quasi-order, vector-order, and weak top-termination barriers for $\mathcal{T}^{\mathrm{rev}}$ (Theorem A1', Corollaries A1 and A2, and the WQO weak top-termination barrier), and the right-to-left binary-zero pumping bridge, polynomial dominance-graph pumping theorem, and uniform slice-dichotomy theorem for $\mathcal{T}$ (Theorems B1 ($I_f$ branch), B2, B3 for slice-dichotomous and nonnegative-integer polynomial maps, and controls).
- **OpenAI GPT-6.2 Sol:** Checked the soundness of the common-context link criterion, proved the binary-one ($I_t$), alternating ($I_f \circ I_t$, $I_t \circ I_f$), and bounded-contraction pumping barriers for plain $\mathcal{T}$ (Theorem B1's $I_t$, $I_f \circ I_t$, and $I_t \circ I_f$ branches and `SolTFiniteContraction`), independently derived the coordinate-slice route to the right-to-left comparison, recompiled the `v1.1.0` WQO bundle and `LinearOrderBarrier.lean` under official Lean 4.36.0, proved the two-derivation pointwise barrier, the integer- and real-coefficient polynomial corollaries of Theorem B3, the two-branch $\mathbb{N} \times A$ barrier (Theorem E), and the finite-tail reduction and written bounded-run obstruction in Section 5.2.
- **Anthropic Claude Fable:** Proposed the common-context link criterion, the unary counter-splitting construction, and the prefix-through-common-suffix comparison framework, proved the left-to-right total-preorder barrier for the two $R$-rules (`LinearOrderBarrier.lean`), recompiled the unary/link-criterion package (`Unary-WQO`), the `v1.1.0` WQO bundle, the Theorem E bundle, the Section 5.2 finite-tail reduction, and the five other companion modules (`SolRLPowerComparison.lean`, `OpusSimplificationCertificate.lean`, `CollatzRLTotalPreorderBarrier.lean`, `OpusTotalCollapse.lean`, `OpusLimitExample.lean`) under official Lean 4.36.0, derived the binary near-coincidence identity, and executed the three exact-arithmetic finite-link scans (`pumped_scan.c`, `ones_scan.c`, `mixed_scan.c`) in Section 5.2.
- **Anthropic Claude Opus:** Independently reconstructed the arithmetic and order arguments, recompiled the `v1.1.0` WQO bundle, the one-pair extension, the 22-module `v1.2.0` polynomial-pumping bundle, the signed/real polynomial archive, Sol's $I_t$ and $I_f \circ I_t / I_t \circ I_f$ pumping archives, the Theorem E bundle, and `LinearOrderBarrier.lean` under official Lean 4.36.0, proved the single-derivation simplification-order certificate and the contracting-coordinate limit model (Example 5.1), independently reproved the total well-order collapse theorem (whose statement first appeared in the author's own Lean text of 8 December 2026), derived the exact LR/RL link equations in Section 5.2, independently checked the written bounded-run obstruction proof in Section 5.2, and verified the classical and rewriting references from primary texts.
- **Google Gemini Neon:** Supplied the formalised literal rewrite traces for $\mathcal{Z}$, $\mathcal{L}$, and $\mathcal{W}''$ (`CollatzLandZBarriers.lean`), checked the sparse linking arithmetic and literal rewrite traces, recompiled the four new modules of `Unary-WQO` (`Subfamily`, `UnaryBarrier`, `ContextCriterion`, `EasyUnary`) and verified their definitions outside both criterion-author and formaliser laboratories, proved the right-to-left total-preorder classification and both sharpness controls (`CollatzRLTotalPreorderBarrier.lean`), recompiled `SolRLPowerComparison.lean`, `OpusSimplificationCertificate.lean`, `OpusLimitExample.lean`, `OpusTotalCollapse.lean`, and the uniform slice-dichotomy package under official Lean 4.36.0, verified the recent Collatz-rewriting references from primary texts, and drafted the manuscript prose.

Mathematical assurance for every formally verified statement rests on kernel compilation under official Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, zero `sorry`, zero custom axioms, zero `native_decide`)—on plain Lean 4.36.0 (and shipped `Std` only, with zero Mathlib dependency) for every core theorem except the real-coefficient polynomial corollary of Theorem B3 and the Section 5.2 finite-tail reduction, which use pinned Mathlib (`fc4f59e5`)—together with recompilation of each module by a system other than its author (recorded with public repository tags, URLs, and digests in Appendix A), with the main exported statements and their definitions read by the recompiling system. No human has checked the proofs line by line; a reader who wishes to rely on a theorem needs to inspect only its statement and definitions.

---

## References

- **[Che26]** `Chessing234`, *collatz* Lean formalisation (`Collatz/Strategy/Rewriting.lean`, `no_simplification_order`, commit `5907d2342ae461b0dbc605a4fb72bae3e29343da`), GitHub, 2026.
- **[Der82]** N. Dershowitz, *Orderings for term-rewriting systems*, Theoretical Computer Science 17 (1982), no. 3, 279–301, `doi:10.1016/0304-3975(82)90026-3`.
- **[Der87]** N. Dershowitz, *Termination of rewriting*, Journal of Symbolic Computation 3 (1987), 69–116.
- **[Dic13]** L. E. Dickson, *Finiteness of the odd perfect and primitive abundant numbers with $n$ distinct prime factors*, American Journal of Mathematics 35 (1913), no. 4, 413–422, `doi:10.2307/2370405`.
- **[EWZ08]** J. Endrullis, J. Waldmann, and H. Zantema, *Matrix interpretations for proving termination of term rewriting*, Journal of Automated Reasoning 40 (2008), no. 2–3, 195–220, `doi:10.1007/s10817-007-9087-9` (vector order: Section 4, p. 201).
- **[FZ96]** M. C. F. Ferreira and H. Zantema, *Total termination of term rewriting*, Applicable Algebra in Engineering, Communication and Computing 7 (1996), no. 2, 133–162, `doi:10.1007/BF01191381` (definitions checked from Utrecht technical report RUU-CS-92-42, 1992).
- **[Hig52]** G. Higman, *Ordering by divisibility in abstract algebras*, Proceedings of the London Mathematical Society (3) 2 (1952), 326–336, `doi:10.1112/plms/s3-2.1.326`.
- **[HW06]** D. Hofbauer and J. Waldmann, *Termination of string rewriting with matrix interpretations*, in *Term Rewriting and Applications (RTA 2006)*, LNCS 4098, Springer, 2006, pp. 328–342, `doi:10.1007/11805618_25`.
- **[KK26]** Kh. Kadyrbekov and D. Kadirbekov, *Obstructions to Low-Dimensional Natural Matrix Interpretations for a Mixed-Base Collatz Rewrite System*, Zenodo, 2026, version 1.0.1, `doi:10.5281/zenodo.22098492` (concept `doi:10.5281/zenodo.22097841`, unrefereed).
- **[Mat00]** E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers. II*, Izvestiya: Mathematics 64 (2000), no. 6, 1217–1269, `doi:10.1070/IM2000v064n06ABEH000314`.
- **[Nas26]** H. Nashida, *Natural-number and arctic matrix interpretations alone make no progress, in any dimension, on the Collatz rewriting system*, revision 5, Zenodo, 2026, record `23397105`, concept DOI `10.5281/zenodo.23147025` (unrefereed).
- **[Val26]** L. Valbuena, *Two-coordinate obstructions for affine interpretations of the Yolcu–Aaronson–Heule Collatz system*, 28 September 2026, Zenodo, version `2026.09.28.5`, `doi:10.5281/zenodo.23025885` (concept `doi:10.5281/zenodo.23021640`, unrefereed).
- **[YAH21]** E. Yolcu, S. Aaronson, and M. J. H. Heule, *Mixed Base Rewriting for the Collatz Conjecture*, 17th International Workshop on Termination (WST 2021), 2021.
- **[YAH23]** E. Yolcu, S. Aaronson, and M. J. H. Heule, *An automated approach to the Collatz conjecture*, Journal of Automated Reasoning 67 (2023), no. 2, art. 15, `doi:10.1007/s10817-022-09658-8`; `arXiv:2105.14697v3` (theorem, definition, example, and section numbers cited in this paper refer to `arXiv:2105.14697v3`).
- **[Zan05]** H. Zantema, *Termination of string rewriting proved automatically*, Journal of Automated Reasoning 34 (2005), no. 2, 105–139.

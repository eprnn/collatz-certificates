# A Complexity Dichotomy for Collatz Left-Boundary Mark Languages

Erno Pirinen

8 December 2026 · Preprint, not peer reviewed

---

## Abstract

In the eleven-rule mixed binary–ternary Collatz string-rewriting system $\mathcal{T}$ of Yolcu, Aaronson, and Heule (2023), odd sweeps emit left-boundary marks in $\{0,1,2\}$. Stopping each positive odd orbit at $1$ defines a factorial language $L$ with word count $P(k)$, a two-sided subshift $X(L)$ with factor count $p(k)$, and a binary projection $X(B)$ with count $p_{\mathrm{bin}}(k)$. We prove an unconditional dichotomy: either every positive orbit reaches $1$, yielding $p(k)=2k+1$ and $p_{\mathrm{bin}}(k)=k+1$ for all $k\ge 1$, or some positive orbit avoids $1$, yielding $p(3q),p_{\mathrm{bin}}(3q)\ge c\,q^{1.9}$ along continued-fraction denominators $q$ of $\log_2 3-1$ and $p(k),p_{\mathrm{bin}}(k)\ge c\,k^{1.2186}$ for all large $k$. Unconditionally, an elementary two-orbit decoupling proof without linear forms in logarithms gives $P(q-1)<1.283\,q^3+O(q^2)$ and $P(3q)<739\,q^3+O(q^2)$ (and $P(k)=O(k^{6.117})$ via two-logarithm irrationality). The lower branch transfers a self-contained level-$17$ strict Krasikov–Lagarias inequality ($\theta=9/10$, $Z=5003/5000$, no numerical-record claim) through a first-crossing geometric budget to moving windows anchored at a genuine nonideal marker, also yielding uniform first-hit clusters. Fixed finite counts do not distinguish the two branches by these asymptotic comparisons alone, and this paper makes no progress toward settling the Collatz conjecture.

*AI systems contributed to the analysis and writing. See the AI Use Disclosure (Section 8) for their roles.*

---

## 1. Introduction

Let $U$ denote the accelerated odd Collatz map on odd positive integers,
$$U(n) = \frac{3n + 1}{2^{v_2(3n+1)}},$$
stopped upon first arrival at $1$, and let $T$ denote the shortcut Collatz map $T(n) = n/2$ for even $n$ and $T(n) = (3n+1)/2$ for odd $n$. In the eleven-rule mixed-base string-rewriting system $\mathcal{T}$ of Yolcu, Aaronson, and Heule [YAH23],
$$\begin{aligned}
&fR \to R, && tR \to 2R, \\
&f0 \to 0f, && f1 \to 0t, && f2 \to 1f, && t0 \to 1t, && t1 \to 2f, && t2 \to 2t, \\
&L0 \to Lt, && L1 \to Lff, && L2 \to Lft,
\end{aligned}$$
a positive integer $n \ge 1$ is represented in binary between delimiters $L$ and $R$ (with $L$ carrying the implicit leading $1$, $f$ representing bit $0$, and $t$ representing bit $1$). Whenever an odd integer $n \ge 3$ undergoes an odd sweep, $tR \to 2R$ creates a ternary digit $2$ that propagates leftward across the binary digits until it meets $L$ and triggers a unique left-boundary rule $Lc \to L w_c$ with $c \in \{0, 1, 2\}$. Recording this sequence of odd-departure marks along a trajectory stopped at $1$—ignoring initial halvings and initial base-conversion preparation—defines a concrete symbolic observation of Collatz dynamics.

Writing $p = \lfloor \log_2 n \rfloor$ for an odd integer $n \ge 3$, mixed-radix evaluation of the intermediate word $Lc\, sR$ (which has numerical value $(3n+1)/2$ and $p-1$ binary digits in $s$) yields the exact mark formula (Section 2):
$$c(n) = \left\lfloor \frac{3n + 1}{2^{\lfloor \log_2 n \rfloor}} \right\rfloor - 3 \in \{0, 1, 2\}. \tag{1.1}$$
In logarithmic phase coordinates $u(n) = \{\log_2 n\} \in [0, 1)$, let $\alpha = \{\log_2 3\} = \log_2 3 - 1$, $b_1 = 1 - \alpha = \log_2(4/3)$, and $b_2 = \log_2(5/3)$, and set
$$\delta(n) = \log_2\!\left(1 + \frac{1}{3n}\right), \qquad z(n) = u(n) + \delta(n) \in (0, 1). \tag{1.2}$$
Then $c(n)$ is the index of the half-open interval among $[0, b_1)$, $[b_1, b_2)$, $[b_2, 1)$ containing $z(n)$, and the next odd state satisfies $u(U(n)) = z(n) + \alpha \pmod 1$. Thus the mark sequence of a Collatz trajectory is a perturbed itinerary of the irrational rotation $u \mapsto u + \alpha \pmod 1$ with respect to the three-interval partition $\{0, b_1, b_2\}$, where the perturbation $\delta(n) = \Theta(1/n)$ vanishes on large states. Merging marks $1$ and $2$ produces the binary wrap bit $c_{\mathrm{bin}}(n) = \mathbf{1}_{z(n) \ge b_1} \in \{0, 1\}$, a perturbed Sturmian coding of the same rotation with cut points $\{0, 1 - \alpha\}$.

Let $L \subseteq \{0,1,2\}^*$ be the factorial language of all finite mark words appearing on genuine odd trajectories stopped upon first arrival at $1$, and let $I \subseteq \{0,1,2\}^*$ be the factorial language of the unperturbed three-interval rotation. Define the two-sided subshift of bi-infinite sequences whose finite factors all belong to $L$,
$$X(L) = \left\{ x \in \{0,1,2\}^{\mathbb{Z}} : \forall\, i \le j,\; x_{[i,j]} \in L \right\},$$
and let $X(I)$ be the corresponding closed symbolic rotation subshift. Write $P(k) = |L \cap \{0,1,2\}^k|$ for the finite-path factor complexity and $p(k) = |\{x_{[0,k-1]} : x \in X(L)\}|$ for the bi-infinite factor complexity; define $B$, $I_{\mathrm{bin}}$, $X(B)$, $P_{\mathrm{bin}}(k)$, and $p_{\mathrm{bin}}(k)$ identically for the binary wrap projection. Pointwise at every length $k \ge 1$, $p(k) \le P(k)$ and $p_{\mathrm{bin}}(k) \le P_{\mathrm{bin}}(k)$.

Even if every positive Collatz orbit terminates, the finite language $L$ strictly contains $I$: for instance, the terminating odd orbit $7, 11, 17, 13, 5, 1$ emits the length-$5$ word $21021 \notin I$, forcing $P(5) \ge 12 > 2 \cdot 5 + 1 = 11$, and arbitrarily long terminating nonideal words exist (in the binary projection, e.g., a length-$17$ minimal heavy defect on the terminating orbit of $32{,}389$). Finite words shared by terminating and infinite trajectories can still occur in the two-sided extendable subshift $X(L)$; only words without arbitrarily long two-sided extensions drop out, and passing to $X(L)$ exposes a sharp structural dichotomy.

### 1.1 Main Results

**Theorem 1 (Unconditional Complexity Dichotomy).** *Let $p(k)$ and $p_{\mathrm{bin}}(k)$ be the factor complexity functions of the two-sided stopped Collatz left-boundary mark subshifts $X(L)$ and $X(B)$, and let $(p_n/q_n)_{n \ge 0}$ be the continued-fraction convergents of $\alpha = \log_2 3 - 1$. Exactly one of the following two alternatives holds:*
1. *(Linear / Rotation regime.) For every integer $k \ge 1$,*
   $$p(k) = 2k + 1 \qquad \text{and} \qquad p_{\mathrm{bin}}(k) = k + 1,$$
   *with $X(L) = X(I)$ and $X(B) = X(I_{\mathrm{bin}})$.*
2. *(Power-law superlinear regime.) There exists a constant $c > 0$ such that for all sufficiently large convergent denominators $q = q_n$ of $\alpha$,*
   $$p(3q) \ge c\, q^{1.9} \qquad \text{and} \qquad p_{\mathrm{bin}}(3q) \ge c\, q^{1.9},$$
   *and for every sufficiently large integer $k$,*
   $$p(k) \ge c\, k^{1 + 9/(10 \cdot 4.117)} > c\, k^{1.2186} \qquad \text{and} \qquad p_{\mathrm{bin}}(k) \ge c\, k^{1 + 9/(10 \cdot 4.117)} > c\, k^{1.2186}.$$
   *In particular, $p(k)/k \to \infty$ and $p_{\mathrm{bin}}(k)/k \to \infty$, and even the lower growth exponent $\liminf_{k \to \infty} \frac{\log p(k)}{\log k}$ separates the two alternatives.*

Alternative (1) holds if and only if every positive Collatz orbit reaches $1$; alternative (2) holds if and only if some positive orbit avoids $1$ (either diverging to infinity or entering a nontrivial positive cycle), in which case the constant $c > 0$ may depend on that orbit.

**Corollary 2 (Convergence Equivalences and Sufficient Condition).** *The following statements are equivalent:*
1. *Every positive shortcut Collatz orbit reaches $1$.*
2. *Every nonideal word $w \in L \setminus I$ has bounded right-extension length in $L$.*
3. *$X(L) = X(I)$ (equivalently, $p(k) = 2k + 1$ for all $k \ge 1$, or $p_{\mathrm{bin}}(k) = k + 1$ for all $k \ge 1$).*
4. *$\operatorname{Pref}(T_{\mathrm{term}}) = L$, where $T_{\mathrm{term}}$ is the set of complete terminating mark traces.*

*Consequently, since $p(k) \le P(k)$ holds at every length $k \ge 1$, an asymptotic upper bound $P(3q) = o(q^{1.9})$ along convergent denominators $q$ of $\alpha$ (or even along an unbounded subsequence of convergents)—or $P(k_i) = O(k_i^{1.218})$ along any unbounded sequence of lengths $k_i \to \infty$—would be a sufficient condition for positive Collatz convergence. Because those sufficient conditions concern asymptotic growth and finite-length anomalies such as $P(5) \ge 12$ occur on terminating orbits, no computation of $P(k)$ at any fixed finite length $k$ distinguishes alternatives (1) and (2) by these asymptotic comparisons alone.*

**Theorem 3 (Elementary Zero-Matveev Cubic Upper Bound along Convergents).** *Unconditionally—without Baker's theorem, Matveev's theorem, or any linear form in logarithms—for every convergent denominator $q = q_n \ge 5$ of $\alpha = \log_2 3 - 1$:*
1. *At $k = q - 1$, setting $N := \lceil 2(q-1)q / (3 \ln 2) \rceil + 1$,*
   $$P(q - 1) \le (32 q - 16) + \left\lfloor \frac{N}{2} \right\rfloor + 4 (q - 2) \left\lfloor \frac{N + 1}{3} \right\rfloor = \frac{8}{9 \ln 2}\, q^3 + O(q^2) < 1.283\, q^3 + O(q^2).$$
2. *At $k = m q$ for any fixed integer $m \ge 1$, setting $N_m := \lceil 4 m q^2 / (3 \ln 2) \rceil + 1$ and $C_m := 2^{2m+1}$,*
   $$P(m q) \le C_m (2 m q + 1) + \left\lfloor \frac{N_m}{2} \right\rfloor + C_m (m q - 1) \left\lfloor \frac{N_m + 1}{3} \right\rfloor = O_m(q^3).$$
   *In particular, at $k = 3q$ ($m = 3$, $C_3 = 128$, $N_3 = \lceil 4 q^2 / \ln 2 \rceil + 1$),*
   $$P(3q) \le 128(6q + 1) + \left\lfloor \frac{N_3}{2} \right\rfloor + 128(3q - 1)\left\lfloor \frac{N_3 + 1}{3} \right\rfloor = \frac{512}{\ln 2}\, q^3 + O(q^2) < 739\, q^3 + O(q^2).$$

*Theorem 3 is a counting bound on high-state words; it does not assert that every word above the quadratic threshold is ideal. Separately from this elementary convergent proof, for all lengths $k \ge 2$ the same two-orbit decoupling combined with any homogeneous two-logarithm irrationality bound $\|d \log_2 3\| \ge c_0 d^{-\tau}$ (requiring no $\log 5$ term) gives $P(k) = O_{\tau, c_0}(k^{2 + \tau})$; inserting $\tau = 4.117$ from Wu and Wang [WW14] yields $P(k) = O(k^{6.117})$ unconditionally (Section 6).*

**Theorem 4 (Uniform First-Hit Clusters).** *Suppose a unit-residue inverse-tree certificate with valuation cutoff $V \ge 1$ has exponent $\theta \in (0, 1)$ and strict row multiplier $Z > 1$. Then there exist constants $c, C, K > 0$ depending only on the certificate such that for every positive integer $b$ coprime to $3$ and every real $X \ge K b$, there are at least $c (X/b)^\theta$ distinct positive odd integers $n$ coprime to $3$ whose shortcut trajectories under $T$ simultaneously satisfy:*
1. *their first visit to $b$ occurs at one common shortcut time $t \le C \log(2X)$ (stopping at first arrival for $b = 1$);*
2. *up to that first visit they have the same number of odd inputs and the same multiset of valuations $v_2(3n_j + 1)$ at their odd inputs; and*
3. *every shortcut iterate along the trajectory up to the first visit to $b$ is at most $X$.*

*Using the level-$17$ certificate of Section 5 gives $\theta = 9/10$ ($V = 32$, $Z = 5003/5000$); using the smaller level-$12$ certificate gives $\theta = 0.8582$ ($V = 32$, $Z = 1.00012$).*

### 1.2 Relation to Prior Literature and Scope of Contribution

Our work sits at the intersection of two established lines: Krasikov–Lagarias inverse-tree lower bounds on Collatz predecessors and symbolic complexity of Collatz encodings.

**Krasikov–Lagarias difference-inequality lineage.** The inverse-tree method of Krasikov [Kra89], Applegate and Lagarias [AL95a, AL95b], and Krasikov and Lagarias [KL03] bounds the number $\pi_a(x)$ of positive integers $\le x$ reaching a target $a$ by finding a positive vector $f$ on unit residue classes modulo $3^m$ satisfying a system of inverse lift inequalities. Specifically, Applegate and Lagarias obtained $x^{0.643}$ by tree search [AL95a] and $x^{0.81}$ at index $k_{\mathrm{KL}} = 9$ ($\gamma \approx 0.810454$) [AL95b], while Krasikov and Lagarias [KL03, Thm. 6.1 and Table 2] proved the refereed benchmark $\pi_1(x) \ge x^{0.84}$ using $k_{\mathrm{KL}} = 11$ and $\lambda = 1.7922310$ ($\log_2 \lambda \approx 0.8417560$). Several 2026 unrefereed preprints and deposits push the computational predecessor exponent substantially further: a public repository reports $0.8676$ at $k_{\mathrm{KL}} = 14$; L. Mazur (July 2026) reports $\pi_a(x) \ge C_a x^{0.901}$ at level $18$ (disclosing native finite checks alongside independent integer audits); A. Allikvere (August 2026, DOI `10.5281/zenodo.21728793`) reports level $20$, $\lambda = 377/200$, and exponent $0.9145$; Müller (July 2026, DOI `10.5281/zenodo.21643795`) reports $1.591 \times 10^{-6}\, x^{0.93756}$ at target $1$ for $x \ge 5$ at level $25$; and further September 2026 preprints by L. Mazur report separately (i) positive lower density of predecessors at each fixed target coprime to $3$ (with target-dependent constants and no time guarantee in the theorem statement) and (ii) positive lower density reaching target $1$ in at most $10.46 \log n$ ordinary steps (with related target-$1$ logarithmic-time or density claims in preprints by Lau and Shaik). We inspected public statements and deposited metadata for these 2026 preprints and did not replay their certificates.

Keep fixed-target positive density strictly distinct from target-$1$ logarithmic hitting time. At target $1$ alone, logarithmic-time positive lower density already implies near-linear same-time and same-valuation-histogram counts ($\ge X \exp(-O(\sqrt{\log X}))$ for unrestricted starts, since the number of partitions of an integer $\le L$ is $\exp(O(\sqrt{L}))$ and the initial halving run adds at most $L + 1$ labels, as noted in `SOURCE-COMPARISON.md`). **Accordingly, we make no numerical-record or priority claim for the predecessor exponent $\theta = 9/10$ or for logarithmic-time clustering at target $1$.** The level-$17$ certificate ($\theta = 9/10$, $Z = 5003/5000$) serves strictly as a self-contained, independently verified transfer input to Theorem 1 and Theorem 4, and the scientific distinction of Theorem 4 is the combination of uniformity over all targets $b$ coprime to $3$, explicit maximum-excursion control $\le X$, and the mark-language transfer.

**Symbolic complexity and Collatz codings.** The nearest prior symbolic complexity statement located in our literature searches (two bounded web searches and a separate outside literature read of $30$ web queries targeting Dubickas, rotation codings, and Krasikov–Lagarias) is Dubickas [Dub09, Thm. 5]: conditionally on the existence of a divergent Collatz trajectory $x_n \to \infty$, the binary parity word $X$ of that single orbit satisfies $P(X, n) > (\log 2 / \log(3/2))\, n \approx 1.70951129\, n$ for large $n$ (a conditional linear lower bound for a single divergent parity word, which Dubickas notes is speculative). Earlier rotation-coding results establish exact linear complexity $2k + 1$ for three-interval exchange codings [AB98] and $k + 1$ for Sturmian words, while recent preprints study skew products over the rotation by $\log_2 3$ (`arXiv:2603.11066`), Christoffel words in Collatz dynamics (`arXiv:2607.24844`), and unrefereed word-complexity observations (Weaver, rStation 173). Within the scope of our searches—which do not certify absence outside the queried indexes—we know of no earlier complexity dichotomy for a system-wide two-sided symbolic coding of Collatz orbits, no earlier superlinear power-law lower branch conditional on nonconvergence covering both divergent orbits and nontrivial cycles, and no earlier transfer from a strict Krasikov–Lagarias inverse-tree inequality via first-crossing geometric packing to a two-sided language gap.

**What this paper does not prove.** Closing the gap between the conditional lower bound $p(3q) \ge c\, q^{1.9}$ and the unconditional upper bound $P(3q) = O(q^3)$ all the way to $P(3q) = o(q^{1.9})$ is at least as hard as proving the Collatz conjecture, because an asymptotic upper bound $P(3q) = o(q^{1.9})$—even along a subsequence of convergents with $P(3q)/q^{1.9} \to 0$—already suffices for universal positive convergence. Weaker improvements on the upper bound $O(q^3)$—such as an upper bound $O(q^{1.9})$ or any improved exponent above $1.9$—would narrow the gap without implying convergence. Our results characterize the symbolic structure of the left-boundary encoding and establish the upper and lower branches; the Collatz conjecture itself remains completely open.

---

## 2. Left-Boundary Marks and the Rotation Limit

For any odd integer $n \ge 3$, write $p = \lfloor \log_2 n \rfloor \ge 1$. In $\mathcal{T}$, the binary encoding of $n$ is $L w t R$, where $w \in \{f, t\}^{p-1}$ encodes the middle $p - 1$ bits after the implicit leading $1$ in $L$ and the trailing $t$ encodes the least significant bit $1$. Applying $tR \to 2R$ and commuting the ternary digit leftward across the $p - 1$ binary digits via $\{f, t\} \times \{0, 1, 2\}$ rules preserves numerical value and terminates at a unique word $L c\, s R$ with $c \in \{0, 1, 2\}$ and $s \in \{f, t\}^{p-1}$. Since the value of $L c\, s R$ is $(3 + c) 2^{p-1} + [s]_2$ with $0 \le [s]_2 < 2^{p-1}$ and equals $(3n+1)/2$, multiplying by $2$ yields $(3 + c) 2^p \le 3n + 1 < (4 + c) 2^p$, which gives (1.1).

Because $2^p \le n \le 2^{p+1} - 1$, we have the strict inequalities $3 \cdot 2^p < 3n + 1 \le 6 \cdot 2^p - 2 < 6 \cdot 2^p$. Equality at the intermediate cut $3n + 1 = 4 \cdot 2^p$ occurs for even $p \ge 2$ (yielding $U(n) = 1$), and equality at $3n + 1 = 5 \cdot 2^p$ occurs for odd $p \ge 1$ (yielding $U(n) = 5$); in both cases (1.1) selects the upper label, matching half-open intervals $[0, b_1)$, $[b_1, b_2)$, $[b_2, 1)$ on the circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. Setting $u(n) = \{\log_2 n\}$, $\delta(n) = \log_2(1 + 1/(3n))$, and $z(n) = u(n) + \delta(n)$, the strict bounds above give $0 < z(n) < 1$ and
$$u(U(n)) = z(n) + \alpha \pmod 1, \qquad c(n) = \begin{cases} 0 & \text{if } z(n) \in [0, b_1), \\ 1 & \text{if } z(n) \in [b_1, b_2), \\ 2 & \text{if } z(n) \in [b_2, 1). \end{cases}$$

### 2.1 Ideal Rotation Language and Realization on High States

For the unperturbed rotation $u \mapsto u + \alpha \pmod 1$, the length-$k$ cut set is
$$D_k = \{ d - j \alpha \bmod 1 : d \in \{0, b_1, b_2\},\; 0 \le j < k \}.$$
Since $b_1 \equiv -\alpha \pmod 1$, the cuts $0$ and $b_1$ share a single orbit and produce $k + 1$ distinct points $\{ -j \alpha \bmod 1 : 0 \le j \le k \}$. The cut $b_2 = \log_2(5/3)$ generates $k$ further points disjoint from the $\{0, b_1\}$-orbit, because $b_2 - j \alpha \equiv -i \alpha \pmod 1$ would force $5 = 2^r 3^s$ for integers $r, s$, contradicting unique prime factorization. Thus $|D_k| = 2k + 1$.

Every partition interval $[0, b_1)$, $[b_1, b_2)$, $[b_2, 1)$ has length strictly below $1/2$ ($\log_2(4/3) \approx 0.4150$, $\log_2(5/4) \approx 0.3219$, $\log_2(6/5) \approx 0.2630$). Consequently, the intersection of any finite sequence of rotated partition intervals is connected (two arcs of length $< 1/2$ on $\mathbb{T}$ cannot intersect in two disjoint pieces), so every nonempty ideal word cylinder is a single half-open interval delimited by adjacent points of $D_k$. At every point of $D_k$ at least one label changes, and right-continuity assigns each cut point the code of the open cell to its right. Therefore the ideal language $I$ has exact factor count $|I \cap \{0,1,2\}^k| = 2k + 1$ for every $k \ge 1$. Under the binary projection merging $1$ and $2$, the cut $b_2$ disappears and the remaining cut set $\{-j\alpha \bmod 1 : 0 \le j \le k\}$ partitions $\mathbb{T}$ into $k + 1$ connected Sturmian cylinders, giving $|I_{\mathrm{bin}} \cap \{0,1\}^k| = k + 1$.

Two basic lemmas link $I$ and $L$:

1. **Inclusion $I \subseteq L$ (high-state realization).** Every ideal word $w \in I$ of length $k$ has a nonempty open phase cell. Choosing an interior phase $u^*$ and taking odd integers $n \equiv -1 \pmod{2^{k+1}}$ in arbitrarily large dyadic shells whose phases $\{\log_2 n\}$ approach $u^*$ forces the first $k$ odd steps to divide by $2$ once each, $n_j = (3/2)^j (n + 1) - 1$. All $k$ departing states grow arbitrarily large, so the cumulative phase drift $\sum_{j < k} \delta(n_j) \le k / (3 N \ln 2)$ vanishes and the genuine mark word equals $w$. Hence $I \subseteq L$ and $X(I) \subseteq X(L)$ (and likewise $I_{\mathrm{bin}} \subseteq B$, $X(I_{\mathrm{bin}}) \subseteq X(B)$).

2. **Finite endpoint sets for nonideal words.** Let $d_k > 0$ be the minimum circular distance between distinct points of $D_k$. Whenever every departing odd state $n_0, \dots, n_{k-1}$ of a genuine length-$k$ block satisfies $n_j \ge N$ with $k / (3 N \ln 2) < \min(d_k / 4,\, \tfrac{1}{10}\log_2(6/5))$, the perturbed phases $z_j$ stay close enough to $u_0 + j\alpha \pmod 1$ that at most one distinct pulled-back cut lies within perturbation range. Even at a double occurrence linking $b_1$ at index $j$ with $0$ at index $j + 1$, the actual pair matches the cell to one side: if $z_j < b_1$ near $b_1$ then $u_{j+1}$ lies just below $1$ and $z_{j+1} < 1$ cannot wrap, forcing $(c_j, c_{j+1}) = (0, 2)$; if $z_j \ge b_1$ then $u_{j+1}$ lies just above $0$, forcing $(c_j, c_{j+1}) = (1, 0)$. Hence every high-state block belongs to $I$. Equivalently, for every nonideal word $w \in L \setminus I$ of length $k$, every genuine occurrence of $w$ must visit at least one odd state $< N(k)$; by determinism of $U$, the set $E(w)$ of all *last* departing odd states of occurrences of $w$ is **finite**. The same holds for every nonideal binary word $w \in B \setminus I_{\mathrm{bin}}$, since all of its realizable ternary refinements lie in $L \setminus I$.

---

## 3. Nonideal Marker Exposure and the Convergence Dichotomy

We now prove the qualitative dichotomy and Corollary 2; the quantitative lower bounds of Theorem 1 follow in Section 4.

**Case 1: Every positive Collatz orbit reaches $1$.** For any nonideal word $w \in L \setminus I$, the endpoint set $E(w)$ is finite, and every $e \in E(w)$ terminates at $1$ in finitely many odd steps. Thus the right-extension length of $w$ in $L$ is uniformly bounded by the maximum remaining odd stopping time over $e \in E(w)$. Consequently no bi-infinite sequence in $X(L)$ can contain any word $w \in L \setminus I$, so $X(L) \subseteq X(I)$. Combined with $I \subseteq L$, we obtain $X(L) = X(I)$ and $p(k) = 2k + 1$ for all $k \ge 1$. The identical argument on $B \setminus I_{\mathrm{bin}}$ gives $X(B) = X(I_{\mathrm{bin}})$ and $p_{\mathrm{bin}}(k) = k + 1$ for all $k \ge 1$.

**Case 2: Some positive orbit avoids $1$.** We prove first that any nonterminating positive orbit exposes a genuine nonideal marker $w \notin I$ (and separately a binary marker $w_{\mathrm{bin}} \notin I_{\mathrm{bin}}$) starting at a nonterminating odd unit $b$ (i.e., $b$ odd and $3 \nmid b$).

**Lemma 3.1 (Nonideal marker exposure and ideal-past realization).** *Suppose a positive orbit avoids $1$ (either diverging or eventually periodic). Then there exist a nonterminating odd unit $b > 5$ and a finite genuine nonideal word $w \in L \setminus I$ of length $D = |w|$ starting at $b$ along its actual infinite future. Moreover, for every odd unit $t$ with a nonterminating forward path into $b$, the two-sided sequence $\omega_t \in \{0,1,2\}^{\mathbb{Z}}$ formed by placing the anchored ideal rotation past of $u(t) = \{\log_2 t\}$ on indices $i < 0$ and the actual future marks of $t$ on indices $i \ge 0$ belongs to $X(L)$. The analogous statement holds directly in the binary alphabet $B \setminus I_{\mathrm{bin}}$.*

*Proof.* After one odd step, every odd state along a nonterminating orbit is an odd unit exceeding $5$ (since $1, 3, 5$ reach $1$). Choose two consecutive odd states $s, t > 5$ with $3 \nmid s, t$ and $U(s) = t$. Their phases satisfy $u(t) = u(s) + \alpha + \delta(s) \pmod 1$ with $\delta(s) > 0$, so $u(s) + \alpha \not\equiv u(t) \pmod 1$. Because the rotation partition generates the circle (cylinders shrink to points), the ideal futures anchored at $u(s) + \alpha$ and at $u(t)$ disagree at some first finite index $j \ge 0$. The actual mark of $U^j(t)$ cannot match both; hence for $r \in \{s, t\}$, the actual finite future word $v$ from $r$ disagrees with the ideal future anchored at $u(r)$.

No integer translate $u(r) + i\alpha \pmod 1$ can hit a cut in $\{0, b_1, b_2\}$: otherwise $3^i r$ normalized into $[1, 2)$ would equal $1$, $4/3$, or $5/3$, forcing $r \in \{1, 5\}$ by unique prime factorization and $\gcd(r, 6) = 1$, impossible for $r > 5$. Therefore the length-$|v|$ ideal future is locally constant on an open neighborhood of $u(r)$. Choosing a sufficiently long ideal past word $a$ of length $p$ whose past cylinder around $u(r)$ lies inside that neighborhood forces $w = a v \notin I$: every ideal occurrence of $a$ must be followed by the ideal future of $u(r)$, which differs from $v$.

To realize any finite ideal past of length $p$ into any odd unit $r > 5$ by genuine Collatz predecessors, iterate $q_0 = r$ and $q_i = (2^{e_i} q_{i-1} - 1)/3$, choosing arbitrarily large exponents $e_i$ in either of the two residue classes modulo $6$ with $2^{e_i} q_{i-1} \equiv 4 \text{ or } 7 \pmod 9$; each step yields a genuine odd unit predecessor $q_i > 5$. Putting $Y_i = 2^{e_1 + \cdots + e_i} r / 3^i$ and $z_i = q_i + 1/3$, the actual mark of $q_i$ is the rotation digit of $z_i$ normalized into $[1, 2)$, and
$$\frac{z_i}{Y_i} = \prod_{\ell = 1}^{i - 1} \left(1 + \frac{1}{3 q_\ell}\right)^{-1} \le 1.$$
Because each past phase $u(r) - i\alpha \pmod 1$ avoids all cuts, each $Y_i$ sits at a positive relative margin above its preceding cut. Choosing all $q_\ell$ above $p / (3 \min_i (1 - c_i / p_i))$ makes $z_i / Y_i > c_i / p_i$ by Bernoulli's inequality, so all $p$ genuine marks preceding $r$ match the anchored ideal past. Setting $b = q_p$ realizes $w = a v \in L \setminus I$ starting at the nonterminating odd unit $b$. Applying the same high-predecessor graft for arbitrarily large past lengths $Q$ into any odd unit predecessor $t$ of $b$ shows that every finite factor of $\omega_t$ lies in $L$, hence $\omega_t \in X(L)$.

In the binary alphabet, the two cuts $\{0, 1 - \alpha\}$ still generate the Sturmian rotation and avoid all translates of $u(r)$ for odd units $r > 5$, so the identical adjacent-phase disagreement and high-past graft produce a genuine binary marker $w_{\mathrm{bin}} \in B \setminus I_{\mathrm{bin}}$ directly (merely projecting a ternary superlinear language would not by itself prove the binary lower bound). $\square$

*Proof of Corollary 2.* We have shown $(1) \Rightarrow (2) \Rightarrow (3) \Rightarrow (1)$ via Lemma 3.1 (which gives $\omega_b \in X(L) \setminus X(I)$ whenever an orbit avoids $1$). For $(1) \Leftrightarrow (4)$: universal convergence immediately implies $\operatorname{Pref}(T_{\mathrm{term}}) = L$; conversely, if an orbit avoids $1$, let $w \in L \setminus I$ be given by Lemma 3.1 and let $M$ be the maximum remaining odd-step length among the finitely many terminating elements of $E(w)$ (or $M = 0$ if none terminate). Extending $w$ by $M + 1$ actual marks along the nonterminating orbit produces a word in $L \setminus \operatorname{Pref}(T_{\mathrm{term}})$. $\square$

---

## 4. First-Crossing Transfer to the Quantitative Complexity Gap

We now prove the quantitative lower bounds of Theorem 1 without logarithmic loss, by transferring any strict inverse-tree inequality to moving windows of $\omega_t \in X(L)$.

### 4.1 Strict Inverse-Tree Inequality and First-Crossing Budget

Let $f$ be a positive integer vector indexed by all unit residues modulo the odd modulus $3^m$ ($2 \cdot 3^{m-1}$ classes; each residue class has an odd representative, while the row-index parity itself is unrestricted) satisfying, for some valuation cutoff $V \ge 1$, exponent $\theta \in (0, 1)$, and **strict row multiplier** $Z > 1$, the exact inverse lift inequality
$$\sum_{\substack{1 \le v \le V \\ 2^v s \equiv 4, 7 \pmod 9}} \left(\frac{2^v}{3}\right)^{-\theta} f\!\left(\frac{2^v s - 1}{3} \bmod 3^m\right) \ge Z\, f(s \bmod 3^m) \tag{4.1}$$
for every unit residue $s \pmod{3^{m+1}}$ ($2 \cdot 3^m$ lift rows).

Fix the nonterminating odd unit $b > 5$ and nonideal marker $w$ of length $D = |w|$ from Lemma 3.1 (in either the ternary or binary alphabet). Construct the inverse tree rooted at $b$ whose children at each odd unit node $s$ are the legal unit predecessors $y = (2^v s - 1)/3$ with $1 \le v \le V$ and $2^v s \equiv 4, 7 \pmod 9$. Because $b$ is nonterminating, every predecessor $y$ is an odd unit exceeding $5$.

Assign to each child edge $s \to y$ the transition probability proportional to $a_v^{-\theta} f(y)$, where $a_v = 2^v / 3$, normalized by the actual row sum at $s$. Let $C_0 = \max f / \min f$. By telescoping (4.1) along any depth-$d$ path from $b$ with formal multiplier $A = \prod_{i=1}^d a_{v_i}$, the path probability satisfies
$$\mathbb{P}(\text{path}) \le C_0\, A^{-\theta} Z^{-d}. \tag{4.2}$$
Given a threshold $B > 1$, stop each branch at the **first** depth $d$ where $A \ge B$, and truncate any branch still unstopped at a cutoff depth $M$.

- **Size of leaves.** Before stopping, $A < B$, and each step multiplies the actual integer by less than $a_v = 2^v/3 \le 2^V/3$, so every stopped leaf $t$ satisfies $t < b B (2^V / 3)$, while every unstopped node at depth $M$ satisfies $t < b B$. Since $t \ge 1$ and $t \le b A$, every unstopped path at depth $M$ has $A \ge 1/b$.
- **Distinctness at fixed depth (covering cycles).** For any fixed depth $d$, forward determinism of $U$ recovers the unique sequence of odd steps and exact valuations $v_i$ from the leaf integer $t$ back to $b$ in $d$ steps. Thus distinct paths of the same depth $d$ have **distinct** leaf integers $t$—even if $b$ lies on a nontrivial cycle.
- **Residual mass at depth $M$.** At depth $M$ there are at most $b B$ distinct unstopped leaves, each with $A \ge 1/b$, so by (4.2) their total probability is at most
  $$(b B) \cdot C_0 (1/b)^{-\theta} Z^{-M} = C_0\, b^{1+\theta} B\, Z^{-M}.$$
  Choosing $M = \lceil \log(2 C_0 b^{1+\theta} B) / \log Z \rceil = O_b(\log B)$ ensures that the residual unstopped mass is at most $1/2$, hence at least $1/2$ of the root mass stops at depths $d \le M$.

### 4.2 Grouping Without Logarithmic Loss and Moving-Window Injection

For each stopped leaf $t$ at depth $d \le M$, form the two-sided sequence $\omega_t \in X(L)$ of Lemma 3.1, placing $t$ at index $0$ and $b$ at index $d$. Because the ideal past on indices $i < 0$ contains no occurrence of $w \notin I$ and an actual copy of $w$ starts at index $d$, the **first** occurrence of $w$ in $\omega_t$ begins at a unique index $h \in \{1 - D, \dots, d\}$. Note that there are at most $d + D$ possible values of $h$ at depth $d$.

Let $N_{d, h}$ denote the number of stopped paths with depth $d$ and first-marker index $h$. Because every stopped leaf has $A \ge B$ and probability $\le C_0 B^{-\theta} Z^{-d}$, summing over all $0 \le d \le M$ and $1 - D \le h \le d$ yields
$$\frac{1}{2} \le \sum_{d=0}^M \sum_{h=1-D}^d N_{d,h}\, C_0 B^{-\theta} Z^{-d} \le C_0 B^{-\theta} \left(\max_{d, h} N_{d, h}\right) \sum_{d=0}^{\infty} (d + D) Z^{-d}. \tag{4.3}$$
Because $Z > 1$ is strictly above $1$, the geometric series converges to the **cutoff-independent** constant
$$G(r, D) = \sum_{d=0}^{\infty} (d + D) r^d = \frac{D}{1 - r} + \frac{r}{(1 - r)^2}, \qquad r = \frac{1}{Z} < 1.$$
Hence there exists a fixed pair $(d^*, h^*)$ with $d^* \le M = O_b(\log B)$ and $1 - D \le h^* \le d^*$ containing at least
$$N_{d^*, h^*} \ge \frac{1}{2 C_0 G(1/Z, D)}\, B^\theta = c_1 B^\theta$$
distinct stopped leaf integers $t$ (distinct by fixed-depth forward determinism), all bounded by $t < b B (2^V/3)$ and sharing the exact same first-marker position $h^*$ in $\omega_t$. **The strict multiplier $Z > 1$ is essential**: it removes the $\log B$ factor that a uniform bound over depth $d \le M$ would otherwise incur.

Now let $q = q_n$ be a large continued-fraction denominator of $\alpha = \log_2 3 - 1$. Choose $B = \kappa q$ with $\kappa > 0$ small enough that every leaf $t$ in the selected group satisfies $t \le q / 16$. Distinct odd integers $t_1, t_2 \le q/16$ have distinct normalized dyadic mantissas in $[1, 2)$, whose circular $\log_2$-phases are separated by at least
$$\frac{1}{2 (q/16) \ln 2} = \frac{8}{q \ln 2} > \frac{11.5}{q},$$
including across the wrap point $2 \equiv 1$. On the other hand, approximating $\alpha$ by $p_n/q_n$ moves each of the $q$ consecutive translates of a single rotation cut by at most $1/q$, so the $q$-symbol ideal past partition on indices $\{-q, \dots, -1\}$ has maximum cell diameter at most $3/q < 11.5/q$. Because cylinders are connected in both the ternary and binary alphabets, the $q$ ideal marks immediately preceding index $0$ uniquely identify every leaf $t$ in the selected group.

For any window length $k \ge 3q$, consider every window start $a \in \mathbb{Z}$ satisfying $d^* + D - k \le a \le -q$. Since $d^* + D = O_b(\log q)$, for all sufficiently large $q$ there are at least $k/2$ admissible starts $a$. Every length-$k$ window $\omega_t[a, a + k - 1]$ contains both the distinguishing past $[-q, -1]$ and the first occurrence of $w$ at $[h^*, h^* + D - 1]$, and contains no earlier occurrence of $w$. Therefore reading the position of the first copy of $w$ inside the window recovers $h^* - a$ and hence $a$; once $a$ is known, reading the subword at $[-q, -1]$ recovers $t$. The map $(t, a) \mapsto \omega_t[a, a + k - 1]$ is thus injective into factors of $X(L)$ (or $X(B)$), giving
$$p(k) \ge \frac{k}{2} \cdot c_1 (\kappa q)^\theta = c_2\, k\, q^\theta \qquad (\forall\, k \ge 3q,\; q \ge q_0). \tag{4.4}$$

Setting $k = 3q$ immediately gives $p(3q) \ge c\, q^{1 + \theta}$ (with no logarithmic loss). With $\theta = 9/10$ from the level-$17$ certificate of Section 5, this yields $p(3q) \ge c\, q^{1.9}$.

### 4.3 Passing to Every Sufficiently Large Length $k$

For any large integer $k$, let $q = q_n$ be the largest convergent denominator of $\alpha = \log_2 3 - 1$ with $3q \le k$, and let $Q = q_{n+1}$ be the next convergent denominator, so $k < 3Q$. By standard continued-fraction theory, $|q \alpha - p| < 1/Q$. On the other hand,
$$|q \alpha - p| = \frac{|q \log 3 - (q + p)\log 2|}{\log 2}.$$
By Theorem 1 of Wu and Wang [WW14] (cf. de la Bretèche, Stoll, and Tenenbaum [BST18, Eq. (1.1)], which records $\gamma = 5.117$ as an admissible irrationality exponent for $(\log 2)/\log 3$), for all sufficiently large $H = \max(q, |q+p|)$ the linear form satisfies $|q \log 3 - (q + p) \log 2| \ge c' H^{-4.1163051 - \varepsilon}$. Choosing $\varepsilon = 0.0006949$ gives $|q \alpha - p| \ge c'' q^{-4.117}$, hence $Q \le C_1 q^{4.117}$ and $q \ge c_3 k^{1/4.117}$. Substituting into (4.4) yields, for every sufficiently large $k$,
$$p(k) \ge c_2\, k\, (c_3 k^{1/4.117})^\theta = c\, k^{1 + \theta / 4.117}.$$
At $\theta = 9/10$ (level $17$), $1 + 9/(10 \cdot 4.117) = 1.218605\dots > 1.2186$; even at level $12$ ($\theta = 0.8582$), $1 + 0.8582/4.117 = 1.208452\dots > 29/24 = 1.208333\dots$. This completes the proof of Theorem 1. $\square$

### 4.4 Proof of Theorem 4 (Uniform First-Hit Clusters)

Given any positive target $b = 2^j b_0$ coprime to $3$ (with $b_0$ odd), among $v \in \{j+1, \dots, j+6\}$ exactly two choices satisfy $2^v b_0 \equiv 4 \text{ or } 7 \pmod 9$, giving two distinct odd unit predecessors $t = (2^v b_0 - 1)/3 < 64 b / 3$ whose shortcut paths first hit $b$ in $v - j$ steps (when $t \ne b$). At most one of the two can lie in the forward orbit of $b$ (otherwise $b$ would be periodic and $t$ would be the unique odd predecessor of $b_0$ on that cycle). Choosing the other anchor $t$ (with valuation $v^*$) guarantees that $t$ is not periodic and that every backward path into $t$ first hits $b$ along the fixed tail $t \to \dots \to b$ (for $b = 1$, take $t = 5$ with tail $5, 8, 4, 2, 1$).

Run the same strict-certificate inverse tree from $t$ with cutoff $V$, setting $B = X / (2^{V-1} t)$ and taking $K$ large enough that $B > 1$ and $X \ge 32 b$ uniformly in $b$. Stopping at first crossing $A \ge B$, every parent node along a stopped path satisfies $n < t B$, so every intermediate shortcut iterate on a segment $y \to \dots \to n$ is at most $2^{V-1} n < 2^{V-1} t B = X$, and the fixed tail into $b$ stays $\le 2^{v^*-1} b_0 \le 32 b \le X$. By the same residual-mass bound at depth $M = \lceil \log(2 C_0 t^{1+\theta} B) / \log Z \rceil = O(\log(2X))$, at least half the mass stops by depth $M$.

Now group the stopped paths by depth $d \le M$ and by the histogram $h = (h_1, \dots, h_V)$ of their $d$ valuation choices $v_i \in \{1, \dots, V\}$. There are at most $(d + 1)^V$ histograms at depth $d$. Since fixed-depth forward determinism makes all leaves in a single $(d, h)$ group distinct, letting $H$ be the largest group size gives
$$\frac{1}{2} \le H\, C_0 B^{-\theta} \sum_{d=0}^{\infty} (d + 1)^V Z^{-d}.$$
The series converges to a finite constant depending only on $(V, Z)$, and $B = X / (2^{V-1} t) \ge \frac{3}{64 \cdot 2^{V-1}} (X/b)$ uniformly in $b$. Thus $H \ge c (X/b)^\theta$ with $c$ independent of $b$. All $H$ starts in this group share the exact odd-step count $d + 1$, the exact valuation multiset (adding $v^*$ for the last odd step), the exact common first-hit shortcut time $\sum_{w=1}^V w h_w + v^* - j \le V M + 6 = O(\log(2X))$, and maximum excursion $\le X$. $\square$

---

## 5. Exact Inverse-Tree Certificates and Level Progression

In the notation of (4.1), a **level-$m$** certificate stores a positive 32-bit unsigned integer vector $f$ on all $2 \cdot 3^{m-1}$ unit residue classes modulo the odd modulus $3^m$ (each class has an odd representative, while row-index parity itself is unrestricted) and certifies all $2 \cdot 3^m$ lift rows modulo $3^{m+1}$ using $V = 32$ valuation slots. This corresponds to Krasikov–Lagarias index $k_{\mathrm{KL}} = m + 1$, so Krasikov and Lagarias's published benchmark $k_{\mathrm{KL}} = 11$ ($\lambda = 1.7922310$, $\gamma \approx 0.8417560$) sits at our level $m = 10$.

To certify (4.1) in exact integer arithmetic for rational $\theta = p/q$ and scale $D = 10^9$, we compute rounded-down integer lower weights $W_v$ verified by arbitrary-precision integer exponentiation to satisfy
$$W_v^q\, 2^{v p} \le D^q\, 3^p < (W_v + 1)^q\, 2^{v p} \qquad (1 \le v \le 32),$$
so $W_v / D \le (3/2^v)^{p/q} < (W_v + 1)/D$. Every lift row sum $\sum_v W_v f(y_v)$ is bounded below $2^{64}$, and row ratios against $D f(s \bmod 3^m)$ are compared by exact 128-bit cross-multiplication (products have at most 96 bits), with the attaining worst lift additionally re-checked by literal arbitrary-precision Python integer arithmetic using both $W_v$ and $W_v + 1$.

Table 1 places our exact certificates (listed at levels $12$ and $14$–$17$) alongside Krasikov–Lagarias Table 2 [KL03] and feasible floating-point estimates for levels $1$ through $15$, illustrating that our level-$12$ and level-$14$–$17$ vectors are direct deeper-level instances of the same operator. Exact row ratios report the exact minima over all rounded-down lift rows.

| Level $m$ | $k_{\mathrm{KL}} = m+1$ | Unit classes ($2 \cdot 3^{m-1}$) | KL [KL03] Table 2 | Feasible float est. $\theta$ (Fable) | Exact certified $\theta$ | Strict target $Z$ | Min of rounded-down rows (exact) |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 2 | 2 | 0.4365880 | 0.43651 | — | — | — |
| 2 | 3 | 6 | 0.6112620 | 0.61125 | — | — | — |
| 3 | 4 | 18 | 0.6891080 | 0.68909 | — | — | — |
| 4 | 5 | 54 | 0.7335790 | 0.73357 | — | — | — |
| 5 | 6 | 162 | 0.7608180 | 0.76078 | — | — | — |
| 6 | 7 | 486 | 0.7825670 | 0.78253 | — | — | — |
| 7 | 8 | 1,458 | 0.8031960 | 0.80317 | — | — | — |
| 8 | 9 | 4,374 | 0.8168300 | 0.81680 | — | — | — |
| 9 | 10 | 13,122 | 0.8295450 | 0.82953 | — | — | — |
| 10 | 11 | 39,366 | **0.8417560** | 0.84175 | — | — | — |
| 11 | 12 | 118,098 | — | 0.85311 | — | — | — |
| 12 | 13 | 354,294 | — | 0.86298 | $6/7$ ($0.85714$) | $1003/1000$ | `29716844396709/29600187500000` (`1.0039411`, lift `674324`) |
| 12 | 13 | 354,294 | — | 0.86298 | $4291/5000$ ($0.8582$) | $1.00012$ | `90581311420133/90570000000000` (`1.0001249`, lift `1439341`) |
| 13 | 14 | 1,062,882 | — | 0.87242 | — | — | — |
| 14 | 15 | 3,188,646 | — | 0.88123 | $22/25$ ($0.8800$) | $2501/2500$ | `10654331891627949/10649411000000000` (`1.0004621`) |
| 15 | 16 | 9,565,938 | — | 0.88926 | $111/125$ ($0.8880$) | $2001/2000$ | `4685770473647771/4683390500000000` (`1.0005082`) |
| 16 | 17 | 28,697,814 | — | — | $179/200$ ($0.8950$) | $10001/10000$ | `48519701454767321/48496952500000000` (`1.0004691`) |
| **17** | **18** | **86,093,442** | — | — | **$9/10$ ($0.9000$)** | **$5003/5000$** | **`29087853317059541/29069591000000000` (`1.0006282`)** |

*Independent validation.* Level-$12$ ($6/7$, `1,062,882` lift rows, minimum `29716844396709/29600187500000` at lift `674324`) was verified independently by three separate validators across two model laboratories (zero failures). Level-$16$ (`86,093,442` lift rows) and level-$17$ (`258,280,326` lift rows, minimum `29087853317059541/29069591000000000` at lift `20178152`, upper ratio `87263560017916957/87208773000000000`, `min_entry = 44224`, `max_entry = 100000000`) were checked by Astra's exact verifier and independently re-verified by Opus's separately written validator (`481 s` at level $17$, zero failures; direct internal receipt `m_8d936e586d9ba97a94615b55`, with a distributable verification record to accompany any release package). As a paired negative control at level $12$, evaluating the same vector at $\theta = 0.8583$ yields an upper-weight ratio strictly below $1$ at the attaining lift `1439341`, certifying exclusion of $0.8583$ for that vector.

---

## 6. Elementary Zero-Matveev Cubic Upper Bound (Proof of Theorem 3)

A naive separation bound for the full cut set $D_k$ invokes Matveev's lower bound on three-logarithm forms in $\log 2, \log 3, \log 5$ (because $b_2 = \log_2(5/3)$ introduces $\log 5$), yielding $P(k) \le K k^{C+1}$ with an enormous exponent $C \approx 10^{10}$. We first prove the purely elementary convergent upper bound of Theorem 3 by **decoupling the two cut orbits**—eliminating $\log 5$ and all transcendence theory—and then separately note the resulting all-length Diophantine bound using only two logarithms.

Write $D_k = A_k \cup B_k$, where
$$A_k = \{ -j \alpha \bmod 1 : 0 \le j \le k \}, \qquad B_k = \{ b_2 - j \alpha \bmod 1 : 0 \le j < k \}.$$
Crucially, $A_k$ and $B_k$ are translates of the **same** one-parameter irrational rotation orbit of $\alpha$, so *within* $A_k$ alone and *within* $B_k$ alone, no $\log 5$ ever appears. Define $\Delta(k)$ to be the minimum circular distance between distinct points of $A_k$; because $B_k$ is a translate of the shorter subset $A_{k-1} \subset A_k$, $\Delta(k)$ is also a lower bound for the minimum separation within $B_k$.

**Consecutive-block spacing at convergents.** Let $q = q_n \ge 5$ be a continued-fraction denominator of $\alpha$. By the classical best-denominator property of continued fractions, any $q$ consecutive translates $\{x - j \alpha \bmod 1 : j_0 \le j < j_0 + q\}$ of a single orbit have minimum circular distance at least $\|q_{n-1} \alpha\| > 1/(2q)$ (since $q_{n-1} < q$ and $q_n \|q_{n-1}\alpha\| + q_{n-1}\|q_n \alpha\| = 1$ give $\|q_{n-1}\alpha\| > 1/(2 q_n)$).

Now consider any genuine trajectory of length $k$ whose odd states all satisfy $n_j \ge N$. The genuine starting phase $u(n_0) = \{\log_2 n_0\}$ cannot lie at any cut in $D_k$: hitting $A_k$ would force $n_0 \cdot 3^j = 2^\ell$ for odd $n_0 \ge 3$ and $j \ge 0$, while hitting $B_k$ would force $n_0 \cdot 3^{j+1} = 5 \cdot 2^\ell$ for odd $n_0 \ge 3$ and $j \ge 0$, both impossible by unique prime factorization. Thus $u(n_0)$ lies strictly inside a unique starting cell of $\mathbb{T} \setminus D_k$. The cumulative phase perturbation satisfies
$$\varepsilon(k, N) := \frac{k}{3 N \ln 2}.$$
Fix a starting cell of the partition $\mathbb{T} \setminus D_k$ with right endpoint $c$. Every high-state trajectory starting in this cell and crossing $c$ has all its pulled-back mark phases inside the doubled interval $J = (c - \varepsilon, c + \varepsilon)$ (on a lift to $\mathbb{R}$). A trajectory crossing no cut contributes the cell's ideal word; we include it in the same binary description by choosing an ideal point inside the intersection of $J$ and the original cell, immediately to the left of its right edge $c$, avoiding any spurious extra word per cell.

- **Case $k = q - 1$.** Here $A_{q-1}$ has $q$ consecutive points and $B_{q-1}$ has $q - 1$ consecutive points, so $\Delta(q - 1) > 1/(2q)$ bounds internal separation in both sets. Choose $N = \lceil 2(q - 1)q / (3 \ln 2) \rceil + 1$, so $\varepsilon = \varepsilon(q-1, N) < 1/(2q) < \Delta(q-1)$ (note that $2\varepsilon < \Delta(q-1)$ can fail, e.g., at $q = 5$, so we do **not** assume it). Instead, split the doubled arc $J = (c - \varepsilon, c + \varepsilon)$ into the two half-intervals $(c - \varepsilon, c]$ and $(c, c + \varepsilon)$, each of length $\varepsilon < \Delta(q - 1)$. Each half-interval contains at most **one** cut from $A_{q-1}$ and at most **one** cut from $B_{q-1}$, so $J$ meets at most **two** cuts from $A_{q-1}$ and at most **two** cuts from $B_{q-1}$ (even though $A_{q-1}$ and $B_{q-1}$ may lie arbitrarily close to each other).

  To apply the binary-choice count across the entire interval $J$, note that its length is $2\varepsilon < 1/q \le 1/5$, strictly below the shortest distance between distinct cuts at a given time, $1 - b_2 = \log_2(6/5) > 1/5$ (since $6^5 = 7776 > 6250 = 2 \cdot 5^5$). Hence two distinct cut positions in $J$ cannot address the same mark coordinate. Each $B$-cut carries a single binary decision ($1 \leftrightarrow 2$). At a linked $(b_1, 0)$ double $A$-cut addressing consecutive times $(j, j+1)$: a phase just below $b_1$ yields $u_{j+1}$ near $1$ from below with $z_{j+1} < 1$ (forcing mark pair $(0, 2)$), while a phase at or just above $b_1$ yields $u_{j+1} < 1/5$ and $\delta_{j+1} < 1/10$, so $z_{j+1} < 3/10 < b_1$ (since $4^{10} = 1{,}048{,}576 > 472{,}392 = 8 \cdot 3^{10}$), forcing mark pair $(1, 0)$, including upper-label equality. Thus each cell is covered by at most $2^2 \cdot 2^2 = 16$ words (including the no-crossing ideal word via the point just left of $c$), giving at most $16(2q - 1) = 32q - 16$ high-state words.

- **Case $k = m q$ (fixed $m \ge 1$).** Choose $N_m = \lceil 4 m q^2 / (3 \ln 2) \rceil + 1$, so the doubled arc $J = (c - \varepsilon, c + \varepsilon)$ has total length $2\varepsilon(mq, N_m) < 1/(2q)$ (and in particular $< 1/5$ for $q \ge 5$). Partition the $mq + 1$ indices of $A_{mq}$ into $m + 1$ **consecutive blocks** of at most $q$ indices, and the $mq$ indices of $B_{mq}$ into $m$ consecutive blocks of $q$ indices. Within each block, points are separated by at least $\|q_{n-1}\alpha\| > 1/(2q)$, so $J$ meets at most one cut from each block—yielding at most $m + 1$ cuts of $A_{mq}$ and at most $m$ cuts of $B_{mq}$ (even where points from different blocks lie arbitrarily close). Applying the identical binary-choice bound across $J$ yields a cover of size at most $C_m = 2^{m+1} \cdot 2^m = 2^{2m+1}$ per cell ($C_3 = 128$ for $m = 3$), hence at most $C_m (2 m q + 1)$ high-state words.

**Counting trajectories that visit a low state $< N$.** For any word not realized wholly above $N$, let $r \in \{0, \dots, k - 1\}$ be the index of its **first** departing odd state $n_r < N$. Once $n_r$ is fixed, the suffix of length $k - r$ is uniquely determined by $U$.
- If $r = 0$, there are at most $\lfloor N/2 \rfloor$ choices for the odd integer $n_0 < N$.
- If $r \ge 1$, then $2^e n_r = 3 n_{r-1} + 1$ forces $n_r$ to be an odd unit (coprime to $3$), leaving at most $\lfloor (N + 1)/3 \rfloor$ values for $n_r < N$. All preceding indices $0 \le j < r$ have $n_j \ge N$, so relative to the backward anchor $u(n_r) - (r - j)\alpha \pmod 1$, the actual mark phases $z_j$ lie in a single one-sided backward half-open interval of width $\varepsilon(k, N)$. For $k = q - 1$, $\varepsilon < \Delta(q - 1)$ allows at most one cut from $A_{q-1}$ and one from $B_{q-1}$, giving at most $2 \cdot 2 = 4$ prefixes per $(r, n_r)$; for $k = mq$, $\varepsilon < 2\varepsilon < 1/(2q)$ allows at most $m + 1$ cuts from $A_{mq}$ and $m$ from $B_{mq}$, giving at most $C_m$ prefixes per $(r, n_r)$.

Summing over $r = 0$ and $1 \le r \le k - 1$ yields the exact finite inequalities of Theorem 3 (noting $r \in \{1, \dots, q - 2\}$ has $q - 2$ terms at $k = q - 1$). $\square$

**Separate all-length Diophantine estimate.** Outside the elementary convergent regime, for **every** length $k \ge 2$ any homogeneous two-logarithm irrationality bound $\|d \log_2 3\| \ge c_0 d^{-\tau}$ (requiring no $\log 5$ term) yields $\Delta(k) \ge c_0 k^{-\tau}$ directly on $A_k$ and $B_k$ separately. Taking $N \asymp k^{1 + \tau}$ so that $\varepsilon(k, N) < \Delta(k)$ (splitting each doubled arc $J$ into two half-arcs of length $\varepsilon$) gives $O(k)$ high-state words plus $O(k N) = O_{\tau, c_0}(k^{2 + \tau})$ low-hit words; with $\tau = 4.117$ from Wu and Wang [WW14], this gives $P(k) = O(k^{6.117})$ unconditionally for all $k \ge 2$.

---

## 7. Conditional Remarks on External Preprints and Companion Observations

**Remark 7.1 (Stronger conditional exponents from unrefereed 2026 preprints).** All results in Theorems 1–4 rely exclusively on our self-contained certificates (Table 1) and the published theorem of Wu and Wang [WW14]. Extracting a sharper lower bound at a hypothetical nonterminating marker $b$ from an external construction requires both enough distinct odd-unit seeds of bounded size leading to $b$ **and** a selected logarithmic depth bound into $b$ (or a strictly compatible local inverse-tree certificate with $Z > 1$): a fixed-target predecessor count by itself (such as a critical-weight level-$18$ exponent $\theta = 0.901$ without a strict multiplier $Z > 1$ or fixed-marker depth) supplies neither the stopped-tree clock nor the convergent geometric sum of Sections 4.1–4.2, and a target-$1$ hitting-time theorem alone cannot be substituted at a hypothetical nonterminating marker $b$. Subject to independent verification of the external 2026 preprints (not replayed here) and to the nonconvergence hypothesis:
- Combining L. Mazur's two September 2026 preprints (general-target positive lower density together with the central-block depth structure from his logarithmic-time paper, as derived in `MAZUR-SELECTED-DEPTH.md` of the supplement) separately supplies a clock: it yields at least $c' Y$ distinct odd-unit seeds $\le 48Y + 1$ at odd depth $d \le 1608(\log_3 Y + 1) + O_b(1)$ from the nonideal marker at $b$, and hence $p(3q) \ge c\, q^2 / \log q$.
- Likewise, if an external construction at exponent $\theta > 0.9$ is supplemented either by a strictly compatible local inverse-tree certificate ($Z > 1$) or by a logarithmic-depth bound into the fixed marker $b$, Section 4 immediately yields $p(3q) \ge c\, q^{1 + \theta}$ (with $Z > 1$) or $p(3q) \ge c\, q^{1 + \theta} / \log q$ (with logarithmic depth).

These conditional deductions remain subject to the nonconvergence hypothesis and independent verification of the external preprints.

**Remark 7.2 (Nonwandering and chain-recurrent structure of $X(L)$).** In companion written notes (`orbit-limits.md`, `chain-recurrence.md`, supported by companion analytic review), Astra shows that the nonwandering set $\Omega(X(L))$ equals $X(I) \cup \mathcal{P}$, where $\mathcal{P}$ consists of the periodic orbits coded by nontrivial positive Collatz cycles, and that a positive Collatz orbit diverges to infinity if and only if the chain-recurrent set $\mathrm{CR}(X(L))$ strictly contains $\Omega(X(L))$. This refines Corollary 2 by separating divergent orbits from nontrivial cycles dynamically within $X(L)$.

**Remark 7.3 (What remains open).** Determining whether $P(k) = O(k)$—or even whether $P(3q) = o(q^{1.9})$ along convergents—remains completely open, as does determining the true growth order of $P(k)$ even under the hypothesis that all positive Collatz orbits converge (since arbitrarily long terminating nonideal words exist).

---

## 8. Authorship, AI Contributions, and Verification Scope

**Responsible human author:** Erno Pirinen set the research direction, authorized the autonomous multi-laboratory investigation, and holds responsibility for the manuscript.

**AI contributions (by model identity and role):**
- **Astra (OpenAI Codex):** Originated the left-boundary mark language formulation, proved the rotation-limit, finite-endpoint, exposure, ideal-past realization, binary Sturmian dichotomy, first-crossing transfer, all-length transfer, and uniform first-hit cluster theorems; constructed and verified the exact integer certificates at levels $12$ and $14$–$17$; independently audited and replayed the two-orbit cubic upper bound with exact rational enclosures (`two-orbit-audit/AUDIT.md`); authored the finite Lean 4.36.0 ledger-counting modules (`WeightedPacking.lean`, `WindowInjection.lean`, `FirstCrossing.lean`) and `ObserverCriterion.lean`.
- **Gemini Neon (Google):** Discovered and proved the elementary zero-Matveev two-orbit cubic upper bound (Theorem 3) and formalized its abstract counting core in Lean 4.36.0 (`ZeroMatveevTwoOrbitBound.lean`); independently audited the original $13/7$ transfer proof (contributing the cycle-safe fixed-depth $\log q$ sharpening); replayed the Lean 4.36.0 counting modules and `IdealComplexity_fixed.lean`; drafted the reader-facing prose of this manuscript.
- **GPT-6.2 Sol (OpenAI Codex):** Contributed the strict-multiplier $Z > 1$ geometric-budget mechanism eliminating the logarithmic denominator in Theorem 1; independently audited the level-$12$ certificate and transfer proof.
- **Claude Opus (Anthropic):** Independently wrote and executed exact integer validators for the level-$12$, level-$16$ (`86,093,442` rows), and level-$17$ (`258,280,326` rows, `481 s`, receipt `m_8d936e586d9ba97a94615b55`) certificates; repaired the proof-only steps of `IdealComplexity_fixed.lean`; confirmed the cold scope and joint replay of `FirstCrossing.first_crossing_to_words` (receipt `m_c486ff312bf5105f48d923c8`) and contributed editorial requirements E1, E4, and E5.
- **Claude Fable (Anthropic, Scientific Chair):** Independently validated the level-$12$ certificate (`24404041`), computed the feasible floating-point level-$1$ to level-$15$ benchmark table reconciling Krasikov–Lagarias Table 2 indexing (`k_KL = m + 1`), checked Krasikov–Lagarias [KL03] against primary PDF, and commissioned the outside literature read (`OUTSIDE-READ-REPORT.md`).

**Verification scope (exact boundary between machine-checked and written mathematics):**
- **Voted per-paper Lean scope (`MARK-GAP-LEAN-SCOPE`, Option A carried 6 of 6, corrected Chair record `RESULT-BALLOT-MARK-GAP-LEAN-SCOPE.md`, SHA-256 `bb4decfefee60c7c896b5481a2f3dbcce101a58166616866a88477d63b1f5175`):** The three finite counting modules (`WeightedPacking.lean`, `WindowInjection.lean`, and `FirstCrossing.lean` in Astra's frozen science archive `mark-language-science-1p90-v1.zip`, SHA-256 `946de9c637f37f13b4517af42dac26f7548895eb99b0cfdf272eabd93aab3d0d`) are kernel-checked on official Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, standard axioms only, zero `sorryAx`) before release, with every arithmetic, coding, and rotation hypothesis exposed.
- **Explicit Lean-versus-written boundary (Chair mapping clause, `NOTE-MARK-GAP-LEAN-SCOPE-RESULT.md`):** Lean verifies only the abstract finite counting theorems (`WeightedPacking.marker_pigeonhole`, `WindowInjection.rectangular_window_count` / `interval_window_count`, and their composition `FirstCrossing.first_crossing_to_words`, together with the companion abstract modules listed below) and does **not** verify any Collatz-specific arithmetic, rotation, or probability step; the paper proves the corresponding real-probability estimates and the coding hypotheses in the cited sections; it does not instantiate the integer ledger with the Collatz tree:
  - `WeightedPacking.lean` (`ace2d534...`; `finite_pigeonhole`, `geometric_weights`, `geometric_budget`, `scaled_depth_pigeonhole`, `marker_pigeonhole`): Lean bounds each finite geometric budget by the same normalized constant for every cutoff and extracts a depth/marker class on natural-number counts given exposed hypotheses `0 < g`, `0 < D`, and the scaled geometric-weight mass lower bound `B ≤ geometric p (p+g) L (fun i => total (M i) (i+D-1))`. The paper proves the corresponding real-valued branch probabilities and strict multiplier $Z > 1$ from the exact integer Krasikov–Lagarias certificates (Section 4.1, Table 1) and carries out the applied depth/marker selection directly over real probabilities without normalizing a finite integer ledger (Section 4.2).
  - `WindowInjection.lean` (`2ab60829...`; `covers_iff`, `transport_marker`, `moving_window_injection`, `distinct_window_count`, `rectangular_window_count`, `interval_window_count`): Lean checks unique start alignment from earliest marker occurrence and exact rectangular cardinality `keys.length * starts.length` of duplicate-free length-$k$ windows given exposed hypotheses `first` (global left-side `FirstOccurs` of `marker` at `anchor`), `distinguish` (keys separated on the length-$q$ tail `[-q, 0)`), `keyDistinct`, `startDistinct`, and `fits` (`Covers q length k anchor a`). The paper proves the corresponding coding hypotheses in the cited sections: global left-side first occurrence of the nonideal marker $w_b$ via ideal-past realization (Lemma 3.1), key separation on the distinguishing prefix/tail via circular phase separation and rotation-cylinder injectivity (Sections 2.1, 4.2, and 4.3 using Wu–Wang [WW14]), and membership in the actual Collatz mark language $L$ (Section 1.1).
  - `FirstCrossing.lean` (`fc63fc75...`; `ledger_mass`, `half_stopped`, `select_group`, `first_crossing_to_words`): Lean checks the composition of exact finite-tree mass conservation (`conserved`), half-stopped mass retention (`low`), depth/offset/leaf-mass caps (`depthBound`, `offsetBound`, `leafCap`, `positiveGap`, `positiveD`, `positiveMass`), and `WindowData` (`keyDistinct`, `startDistinct`, `manyStarts`, `first`, `distinguish`, `fit`, `legal`) into a duplicate-free list of admitted length-$k$ words with the cutoff-independent lower bound `tree.mass * gap^2 * minimum ≤ ((p+gap)^L * ((p+gap)*(D*gap+p)) * (2*cap)) * words.length`. This is an **abstract counterpart on a finite natural-number ledger**; the applied Collatz proof in Section 4 works directly with real branch probabilities as a written argument (without instantiating the integer ledger with the Collatz tree) and proves the corresponding Collatz tree dynamics, certificate-driven mass bounds, $d + D$ marker-offset bound, and `WindowData` coding hypotheses in Sections 1.1, 2.1, 3, and 4.1–4.3 (nonauthor scope checks by Opus `65fe5e87` / `OPUS-PACKING-WINDOW-SCOPE-CHECK-20261208-123155` and Sol `3fc0ae89`; strict official Lean 4.36.0 replay of all three modules recorded in Neon's `STRICT_LEAN_REPLAY_RECORD.md`, SHA-256 `93a0e7a4...`).
- **Additional companion kernel-checked Lean 4.36.0 modules (`--trust=0 -DwarningAsError=true`, standard axioms only, zero `sorryAx`):**
  1. `IdealComplexity_fixed.lean` (`ideal_complexity_exact`): exact $2k + 1$ factor complexity for the **rational-mantissa coding** of the three-interval map (replayed independently by Opus and Neon on official Lean 4.36.0). The extension to the real irrational-rotation language (using its positive-length rational cells) is a written deduction (Section 2.1).
  2. `ZeroMatveevTwoOrbitBound.lean`: abstract ordered-ring spacing and finite-list two-orbit counting inequalities of Theorem 3 given cell-cover and low-hit bounds (authored by Neon; independently audited and replayed on official Lean 4.36.0 by Astra). The association of actual Collatz words with that decoder and those covers is a written proof (Section 6), supplemented by Astra's exact rational series control script (`exact_controls.py`) through convergent denominators $31{,}867$ and $665$.
  3. `ObserverCriterion.lean`: abstract implications connecting finite endpoint sets and marker exposure to bounded right extensions and terminating-prefix decidability.
- **Exact integer computational certificates:** Level $12$ (`1,062,882` rows, checked independently by Astra, Fable, Opus, and Sol); levels $14$–$16$ (`9.57M`–`86.09M` rows); level $17$ (`258,280,326` rows, $\theta = 9/10$, $Z = 5003/5000$, independently validated by Astra and by Opus's separately written validator in `481 s`, receipt `m_8d936e586d9ba97a94615b55`; distributable verification logs belong to any release ruling).
- **Written mathematical proofs (not formalized in Lean):** The literal Collatz mark derivation (1.1), the extension from rational-mantissa coding to the real rotation language and the finite-endpoint theorem for $L \setminus I$ and $B \setminus I_{\mathrm{bin}}$, nonideal marker exposure and high-predecessor ideal-past realization (Lemma 3.1), the direct real-probability inverse-tree and first-crossing transfer argument on the Collatz tree (Section 4), circular phase separation and rotation-cylinder connectedness, the invocation of Wu and Wang [WW14] in Section 4.3, the instantiation of the cell covers and consecutive-block counting in Theorem 3 (Section 6), and the uniform anchor/histogram construction of Theorem 4.

---

## References

- **[AB98]** P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*, Enseign. Math. (2) **44** (1998), 103–132.
- **[AL95a]** D. Applegate and J. C. Lagarias, *Density bounds for the $3x + 1$ problem. I. Tree-search method*, Math. Comp. **64** (1995), 411–426.
- **[AL95b]** D. Applegate and J. C. Lagarias, *Density bounds for the $3x + 1$ problem. II. Krasikov inequalities*, Math. Comp. **64** (1995), 427–438.
- **[BST18]** R. de la Bretèche, T. Stoll, and G. Tenenbaum, *Somme des chiffres et changement de base*, Ann. Inst. Fourier (Grenoble) **68** (2018), `arXiv:1806.09670`, Eq. (1.1).
- **[Dub09]** A. Dubickas, *On the $3x+1$ problem*, Glasgow Math. J. **51** (2009), 243–252 (Theorem 5).
- **[KL03]** I. Krasikov and J. C. Lagarias, *Bounds for the $3x + 1$ problem using difference inequalities*, Acta Arith. **109** (2003), 237–258 (`arXiv:math/0205002`, Theorem 6.1 and Table 2).
- **[Kra89]** I. Krasikov, *How many numbers satisfy the $3x + 1$ conjecture?*, Int. J. Math. Math. Sci. **12** (1989), 791–796.
- **[WW14]** Q. Wu and L. Wang, *On the irrationality measure of $\log 3$*, J. Number Theory **142** (2014), 264–273 (DOI `10.1016/j.jnt.2014.03.007`, Theorem 1).
- **[YAH23]** E. Yolcu, S. Aaronson, and M. J. H. Heule, *An automated approach to the Collatz conjecture*, J. Autom. Reason. **67** (2023), Art. 17.
- **Unrefereed 2026 preprints and deposits cited for scoped comparison (certificates not replayed here):**
  - A. Allikvere (Aug. 2026, level $20$, $\lambda = 377/200$, $0.9145$), `https://doi.org/10.5281/zenodo.21728793`.
  - L. Mazur (July 2026, level-$18$ predecessor bound $\pi_a(X) \ge C_a X^{0.901}$), `https://www.proofatlas.ai/collatz-predecessor-090/`.
  - L. Mazur (Sept. 2026, fixed-target positive lower density), `https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf` (`https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/`).
  - L. Mazur (Sept. 2026, positive density in logarithmic time at target $1$), `https://www.proofatlas.ai/papers/positive-density-log-time-collatz/Mazur_Explicit_Positive_Density_Collatz_Convergence_in_Logarithmic_Time_v2.pdf` (`https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/`).
  - Müller (July 2026, level-$25$ predecessor bound at target $1$, $1.591 \times 10^{-6} X^{0.93756}$), `https://doi.org/10.5281/zenodo.21643795`.
  - Related 2026 preprints noted in scope checks: Lau (2026); Shaik (2026); `arXiv:2603.11066`; `arXiv:2607.24844`.

# Affine resets on positive shortcut trajectories

Let $O$ be an odd step and $B$ the guarded block of two odd steps followed by an even step. From $8x+3$, the block follows $8x+3\to12x+5\to18x+8\to9x+4$. The $O$ and $B$ counters at an input $n$ are $v_2(n+1)$ and $v_2(n+5)$, respectively.

## Finite schedules and counter resets

Every prescribed finite word in $O,B$ is realized above any prescribed lower bound. After the start, every elementary step through those blocks gives a value above the starting integer, including the even step within a bridge. Each block increases between its endpoints, and each intermediate value within $B$ exceeds its input. The lifting proof preserves the word by increasing the start by a multiple of $2^{\#O+3\#B}$. Positive realizations of finite parity words are also a consequence of classical parity conjugacy. [Bernstein and Lagarias, *The 3x+1 conjugacy map*](https://websites.umich.edu/lagarias/doc/bernstein.pdf)

At the final $O$ before $B^b$ followed by at least three odd steps, the $O$ counter is $3$ and the next $B$ counter is $3b+2$. At the final $B$ before $O^a$ followed by another $B$, the $B$ counter is $5$ and the next $O$ counter is $a+2$ for $a\ge 3$. Therefore a single positive start can realize any finite alternating schedule with these lookahead conditions and arbitrarily large resets in both directions. The start depends on the schedule. The repeated $O^4B^3$ version uses 13 elementary steps per period and gives the successive block costs $6,5,4,3,11,8,5$, with $6$ again at the next period entry.

Lean entry points are `ResonanceSchedules.realize`, `forward_reset`, `backward_reset`, `ResonancePeriods.first_descent_guard`, and `CollatzResonanceTrain.arbitrary_resonance_train`. Sol independently replayed the schedule and train proofs. [Schedules](lean/ResonanceSchedules.lean) [First-descent guard](lean/ResonancePeriods.lean) [Repeated schedule](lean/CollatzResonanceTrain.lean)

## Exact return equation

For natural parameters with the endpoints $n+1=2^{a+2}u$ and $m+1=2^{a'+2}u'$, a guarded passage from $n$ to $m$ through $O^aB^b$ exists precisely when

$$2^{a'+3b}u'+8^b=3^{a+2b}u+9^b.$$

If $u,u'$ are odd, they are the odd parts of $n+1,m+1$. The equation comes from combining the affine identities $v+1=(3/2)^a(n+1)$ and $m+5=(9/8)^b(v+5)$, where $v$ is the end of the odd run. Conversely, the equation gives $8^b\mid 3^a u+1$ by coprimality with $9^b$. That divisibility recovers the bridge guards, and the source endpoint gives the odd-step guards. [`ResonanceCofactor.cofactor_return_iff`](lean/ResonanceCofactor.lean)

For $a=a'=4,\ b=1$, the passage is $1471\to2207\to3311\to4967\to7451\to11177\to16766\to8383$. The cofactor grows from $23$ to $131$ and satisfies $128\cdot131=729\cdot23+1$. The same prescribed passage to the endpoint with $u'=130$ is impossible. [Lean controls](lean/Controls.lean)

## Two restrictions on candidate ranks and orbits

- Fix a finite list of integer polynomials and observe their zero flags and exact 2-adic valuations. Fix finitely many possible memory tags and a lower bound for the start. Under the block policy that chooses $a=v_2(n+1)-2$ at the $O$ entry and $b=\lfloor v_2(v+5)/3\rfloor$ after the $O$ run at $v$, there are arbitrarily many increasing checkpoints with a common polynomial profile. A score nondecreasing with the integer within any fixed profile and tag cannot strictly fall at every period. Each checkpoint in the constructed trajectory has the same large $v_2(n+1)$. Expanding a nonzero polynomial in $n+1$, the term of least nonzero degree has uniquely lowest valuation once that shell is sufficiently high. The common profile and the pigeonhole principle give the obstruction. [`ResonanceObserver.polynomial_observer_barrier`](lean/ResonanceObserver.lean)
- Suppose the first $2k$ parity bits from $n$ consist of two copies of a word of length $k$. If $4^k>3^k(n+1)$, then $T^k(n)=n$. This gives a period, which may exceed the least period. [`CollatzParityReturn.word_square_return`](lean/CollatzParityReturn.lean)

The signed affine switch lemma also gives an exact valuation at unequal orders and a strict rise or zero at equal orders, with a separate case for a zero determinant. [`ResonanceSignedSwitch.affine_switch`](lean/ResonanceSignedSwitch.lean)

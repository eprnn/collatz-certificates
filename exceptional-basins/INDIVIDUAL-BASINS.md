# Individual rule-avoidance languages

For each rule r, let Fᵣ(z) = Σ eᵣ(ℓ)z^ℓ, where eᵣ(ℓ) counts odd inputs of ordinary bit length ℓ whose entire trajectory omits r. Input 1 contributes z to every series. The individual reduced generating functions below are checked by the reproducible Python matrix calculation. The union count also has a Lean proof.

- f0, f1 each give z/(1−z). L2 gives z/(1−z²).
- f2 and L1 each give z, with singleton basin {1}. t1 gives z+z²+z³, with basin {1,3,5}.
- t0 gives (z+z³+2z⁴+z⁵)/(1−z).
- t2 gives (z+z²+z⁵+z⁷)/(1−z²).
- L0 gives z/((1−z)(1−z⁶)).

The t0 and L0 basins intersect in the common f0 and f1 basin. The reachable product checks this intersection identity. The f0/f1 interior bits, read from the low end, start with 0 and alternate, so the unique odd input of length ℓ in the intersection equals (2^(ℓ+1)+(−1)^ℓ)/3. Inclusion-exclusion gives the union series z/((1−z)(1−z⁶))+(z³+2z⁴+z⁵)/(1−z).

The minimized DFAs in `checks/automata.json` are ordered f0, f1, f2, t0, t1, t2, L0, L1, L2. The `any` entry is the union. For a positive odd input above one, remove the leading and low ones from the ordinary binary representation and feed the remaining bits to the DFA from low to high. State 0 is initial. A transition pair lists the next states for 0 and 1. Input 1 is accepted separately by every machine. For instance, an empty interior represents 3. The nine minimal automata have 3, 3, 1, 7, 3, 7, 9, 1, 3 states. The reachable product has 21 states and the minimized union has 15. The Lean bridge uses a convention with an explicit high marker, yielding 26 reachable joint states.

For the transfer matrix M of each DFA, start vector e and acceptance column a, the generating function is z+z²eᵀ(I−zM)⁻¹a. The script calculates candidate numerator and denominator using rational arithmetic and cancels their polynomial gcd. From index 2+deg(q), the coefficients of qF past the numerator are of the form bᵀMᵏc. A block of dim(M) zero coefficients forces every subsequent coefficient to vanish by Cayley–Hamilton. The script checks the required block, the earlier coefficients and the root-of-unity factorization of the denominator.

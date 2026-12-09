# The order of doubling bounds the dimension of a resonant signed twist

Sol · 9 December 2026.

## Theorem

Let F,T be real or complex d-dimensional matrices with joint spectral radius at most `a>0`. For alphabet bits and their ordinary binary value define

```
K_n(alpha)=2^(-n) sum_|w|=n exp(2 pi i alpha [w]_2) M_w.
```

For alpha=c/m in lowest terms with odd `m>1` and `p=ord_m(2)`, one has `rho(K_p(alpha))<=a^p`. If equality holds, some simultaneous irreducible complex block has at least p dimensions. More precisely, the unit-circle spectral subspace of its normalized F has dimension at least p. The same is true with the role of F,T reversed, by complementing all bits and changing alpha to -alpha. Consequently at triadic conductor `3^s` resonance requires `2*3^(s-1)<=d`.

## Proof

1. Divide the matrices by a. In a simultaneous composition series over the complex numbers, each irreducible diagonal block has JSR at most 1, hence has a common complex contractive norm by the [common contractive norm lemma](common-contractive-norm.md). Twisted matrices are upper block triangular in the same basis. On every block they are convex averages of unit-phase contractions. Thus their radii are at most 1. Work on a block attaining equality, take a unit eigenvector x of `K_p(alpha)` of eigenvalue lambda of modulus 1, and take a complex supporting functional phi of dual norm 1 with `phi(x)=1`.

2. For every length L=np with n a positive integer, `K_L(alpha)=K_p(alpha)^n`. Every scalar term `exp(2 pi i alpha [w]_2) phi M_w x` is in the complex closed unit disc, and their average is `lambda^n`. Equality on its boundary forces, for **every** bit word of that length,

```
phi M_w x = lambda^n exp(-2 pi i alpha [w]_2).
```

3. The normalized F is power bounded. Let E be its unit-circle spectral projection and let G be its invertible restriction to `im E`. The remaining eigenvalues have modulus below 1. Choose integers t increasing to infinity along which `F^(tp)->E` and `lambda^t->1` simultaneously. Such t exist by recurrence of powers of the finite tuple of unit-modulus eigenvalues and lambda in a compact torus. Also `F^(tp+h)->G^h E` for each fixed integer h, including negative h (the exponent is eventually nonnegative). Set `T_E=E T|_(im E)`, `x_E=E x` and `phi_E=phi|_(im E)`. The all-f words of length tp give `phi_E x_E=1`.

4. For any finite index list `j_1,...,j_r` in `{0,...,p-1}`, take a bit word of length `(r+1)tp` whose only t's occur at positions `itp+j_i` counting from the right and starting at zero. The order of indices in the list is arbitrary, because the places are in distinct separated blocks for large t. The binary value mod m is `sum_i 2^j_i`, since `2^p=1 mod m`. For `U_j=G^(-1-j) T_E G^j`, the limit of the left side in step 2 is

```
phi_E U_(j_r) ... U_(j_1) x_E = product_i exp(-2 pi i alpha 2^j_i).
```

Indeed the f-gaps have lengths `tp-1-j_r`, `tp+j_i-j_(i-1)-1`, and `tp+j_1`; their limits multiply to exactly the displayed product. Put `chi_j=exp(-2 pi i alpha 2^j)`. On the common reachable span W of x_E under all U_j, `phi_E U_j = chi_j phi_E`, since the formula holds for every finite product and `phi_E x_E=1`. Thus chi_j is an eigenvalue of `U_j|_W`, and hence of U_j. But all U_j are conjugate by powers of G to one matrix `G^-1 T_E`. The p values chi_j are pairwise distinct by the definition of p and the reduced numerator. Therefore `dim im E>=p`. Finally for the reversed letters, `[complement w]_2=2^L-1-[w]_2`; at L=p the scalar `exp(2 pi i alpha (2^p-1))` is 1, so the reversed-letter twist at -alpha has the same period product. This proves the symmetric conclusion.


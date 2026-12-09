# Signed-H Lean companion for v1.18.0

From this directory, with official Lean 4.36.0 on `PATH`, run

```sh
bash rebuild.sh
```

Set `LEAN` to an executable path to choose a different installation of that release. The script checks the release commit, compiles all three sources in a fresh temporary directory, and checks the signatures and axiom dependencies of six exported theorems. Every compilation and theorem check uses `--trust=0` to type-check imports and treats warnings as errors. Its temporary build products are removed on exit. The recorded compiler output is in `compiler-receipt.txt`.

- `DigitQuotientCycles.lean` checks closure, marked-rule occurrence, and coverage of the replay certificates for all ten enumerated digit pairs and eleven original rule labels.
- `DigitQuotientCycleSoundness.lean` imports `DigitQuotientCycles` and proves that, for each enumerated pair and original rule label, quotient invariance and weak decrease on framed original instances force equality on some framed instance of that rule. The score order is assumed reflexive, transitive, and antisymmetric.
- `MacroSuffixTransport.lean` proves that changing the leading `B` of the suffix to `P` takes one base move and one swap per remaining suffix letter in the stated rewrite system.

The compiler's bundled `Lean` and implicit `Init` libraries provide all other imports. The five quotient theorem checks report `propext`, `Classical.choice`, and `Quot.sound`. The suffix transport theorem reports no axiom dependencies.

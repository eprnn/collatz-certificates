import Lake
open Lake DSL

package CollatzMatrixBarrier where
  moreLeanArgs := #["--trust=0", "-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib CollatzMatrixBarrier where
  roots := #[`Base, `Sanity, `Part1Core, `Part2Unary, `Part3Classic, `Part4TopDP, `Corollary1]

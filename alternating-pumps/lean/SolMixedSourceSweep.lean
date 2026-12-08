import PowerCliqueCoverage

namespace SolMixedSourceSweep

open PowerCliqueWQO PowerCliqueCoverage Sym

/-- Sweep a ternary carry through a positive binary prefix. The following low
bits remain in their original positions throughout the sweep. -/
theorem sourceSweep_traced (H : Nat) (c : Carry) (low : Bits) (hH : 0 < H) :
    Traced ((sweep (encode H) c).trace ++ [boundaryRule (sweep (encode H) c).carry])
      (binaryPrefix (encode H) ++ [c.sym] ++ low.map bit ++ [R])
      (closed (encode (2 ^ low.length * (3 * H + c.val) + valueFrom 0 low))) := by
  let run := sweep (encode H) c
  have hhigh : value (run.carry.head ++ run.output) = 3 * H + c.val := by
    have hhead : valueFrom 1 run.carry.head = 3 + run.carry.val := by
      cases run.carry <;> rfl
    rw [value, valueFrom_append, hhead]
    have hs := sweep_value (encode H) c 1
    change 3 * value (encode H) + c.val =
      valueFrom (3 + run.carry.val) run.output at hs
    rw [value_encode H hH] at hs
    exact hs.symm
  have hnum : value ((run.carry.head ++ run.output) ++ low) =
      2 ^ low.length * (3 * H + c.val) + valueFrom 0 low := by
    rw [value, valueFrom_append, valueFrom_affine]
    change 2 ^ low.length * value (run.carry.head ++ run.output) + valueFrom 0 low = _
    rw [hhigh]
  have body : Traced run.trace (binaryPrefix (encode H) ++ [c.sym] ++ low.map bit ++ [R])
      ([L, run.carry.sym] ++ run.output.map bit ++ low.map bit ++ [R]) := by
    simpa [binaryPrefix, List.append_assoc] using
      (sweep_traced (encode H) c).inContext [L] (low.map bit ++ [R])
  have complete := Traced.snoc [] (run.output.map bit ++ low.map bit ++ [R])
    (by simpa only [List.nil_append, List.append_assoc] using body)
    (boundaryRule_mem run.carry)
  rw [← hnum, encode_value]
  simpa [boundaryRule, closed, binaryPrefix, List.map_append, List.append_assoc] using complete

theorem sourceSweep (H : Nat) (c : Carry) (low : Bits) (hH : 0 < H) :
    Path (binaryPrefix (encode H) ++ [c.sym] ++ low.map bit ++ [R])
      (closed (encode (2 ^ low.length * (3 * H + c.val) + valueFrom 0 low))) :=
  (sourceSweep_traced H c low hH).path

private theorem deleteOne (u : Word) (v : Nat) :
    MarkedStep ([f, R], [R]) (u ++ List.replicate (v + 1) f ++ [R])
      (u ++ List.replicate v f ++ [R]) := by
  simpa only [bit, rightOutput, List.append_nil, List.replicate_succ', List.append_assoc,
    List.cons_append, List.nil_append] using
    MarkedStep.single (right_rule false) (u ++ List.replicate v f) []

/-- Erase an arbitrary run of trailing binary zeroes by the rule `fR → R`. -/
theorem deleteZeros (u : Word) (v : Nat) :
    Path (u ++ List.replicate v f ++ [R]) (u ++ [R]) := by
  induction v with
  | zero => simpa using Path.refl (u ++ [R])
  | succ v ih => exact (deleteOne u v).path.trans ih

theorem deleteZeros_marked (u : Word) (v : Nat) (hv : 0 < v) :
    MarkedStep ([f, R], [R]) (u ++ List.replicate v f ++ [R]) (u ++ [R]) := by
  cases v with
  | zero => omega
  | succ v => exact (deleteOne u v).append (deleteZeros u v)

#print axioms sourceSweep
#print axioms deleteZeros_marked

end SolMixedSourceSweep

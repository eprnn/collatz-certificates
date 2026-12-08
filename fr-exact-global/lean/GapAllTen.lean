import GapComplexity
import GapLowerLiteral

namespace GapAllTen
open GapCanonical (Guarded odds literal)
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step Follows)
open PowerCliqueTrace (canonicalTrace)

def endpoint : List Parity → Nat → Nat
  | [], x => x
  | _::ps, x => endpoint ps (step x)

private theorem step_trace (p : Parity) (x : Nat) (large : 1 < x)
    (parity : x % 2 = if p = .odd then 1 else 0) :
    Traced (canonicalTrace [p] x) (closed (encode x)) (closed (encode (step x))) := by
  by_cases stay : 1 < step x
  · apply PowerCliqueTrace.canonicalTrace_traced
    cases p <;> exact ⟨large,parity,rfl,stay⟩
  · have two : x=2 := by
      unfold step at stay
      split at stay <;> omega
    subst x
    cases p with
    | odd => contradiction
    | even =>
      have s := Traced.snoc [L] [] (Traced.nil ([L,f,R])) (right_rule false)
      change Traced [([f,R],[R])] _ _
      simpa [step, encode, closed, binaryPrefix, bit, rightOutput] using s

theorem guarded_trace (ps : List Parity) (x : Nat) (g : Guarded ps x) :
    Traced (canonicalTrace ps x) (closed (encode x)) (closed (encode (endpoint ps x))) := by
  induction ps generalizing x with
  | nil => exact Traced.nil _
  | cons p ps ih =>
    obtain ⟨large, parity, tail⟩ := g
    have h := (step_trace p x large parity).trans (ih (step x) tail)
    simpa only [canonicalTrace, List.append_nil, endpoint] using h

private theorem tR_hit (ps : List Parity) (x : Nat) (hasOdd : 0 < odds ps) :
    ([t,R],[d2,R]) ∈ canonicalTrace ps x := by
  induction ps generalizing x with
  | nil => contradiction
  | cons p ps ih =>
    cases p with
    | odd =>
      apply List.mem_append_left
      change ([t,R],[d2,R]) ∈ oddTrace (encode (x/2))
      simp [oddTrace]
    | even => exact List.mem_append_right _ (ih _ hasOdd)

theorem ten_rule_window (ps : List Parity) (x : Nat) (g : Guarded ps x) (many : 8 ≤ odds ps) :
    Traced (canonicalTrace ps x) (closed (encode x)) (closed (encode (endpoint ps x))) ∧
    ∀ q ∈ rules, q ≠ ([f,R],[R]) → q ∈ canonicalTrace ps x := by
  refine ⟨guarded_trace ps x g, ?_⟩
  intro q hq hne
  have aux := GapCanonical.eight_odd_steps_cover ps x g many
  simp [rules] at hq
  rcases hq with h|h|h|h|h|h|h|h|h|h|h <;> subst q
  · exact False.elim (hne rfl)
  · exact tR_hit ps x (by omega)
  · exact aux 0 (by decide)
  · exact aux 1 (by decide)
  · exact aux 2 (by decide)
  · exact aux 3 (by decide)
  · exact aux 4 (by decide)
  · exact aux 5 (by decide)
  · exact aux 6 (by decide)
  · exact aux 7 (by decide)
  · exact aux 8 (by decide)

end GapAllTen

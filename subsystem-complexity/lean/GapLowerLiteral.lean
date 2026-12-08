import GapCanonical

namespace GapLowerLiteral
open GapCanonical (literal odds Guarded)
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity Follows step)
open PowerCliqueTrace (canonicalTrace)

/-- Write out the steps through the final omitted odd rule. Every state of each
itinerary, including the last, is greater than one. -/
def itinerary (r : Nat) : List Parity :=
  let o := Parity.odd
  let e := Parity.even
  match r with
  | 0 => [o,e,o,o,e,e,o]
  | 1 => [o,o]
  | 2 => [o]
  | 3 => [o,e,o,o,o,e,o,e,e,o]
  | 4 => [o,e,o,o,o]
  | 5 => [o,e,o,e,o,e,o,e,e,e,o,e,o,e,o]
  | 6 => [o,o]
  | 7 => [o,e,o,o,o]
  | _ => [o,o,e,o,e,o]

def endpoint (r : Nat) := #[17,8,5,8,26,326,8,188,56].getD r 0

private def followsDec : (ps : List Parity) → (x y : Nat) → Decidable (Follows ps x y)
  | [], x, y => inferInstanceAs (Decidable (x=y ∧ 1<x))
  | .odd :: ps, x, y =>
    let _ := followsDec ps (step x) y
    inferInstanceAs (Decidable (1<x ∧ x%2=1 ∧ Follows ps (step x) y))
  | .even :: ps, x, y =>
    let _ := followsDec ps (step x) y
    inferInstanceAs (Decidable (1<x ∧ x%2=0 ∧ Follows ps (step x) y))

private local instance (ps : List Parity) (x y : Nat) : Decidable (Follows ps x y) :=
  followsDec ps x y

/-- Direct replay against the original literal canonical trace. -/
theorem lower (r : Nat) (hr : r < 9) :
    Follows (itinerary r) (Gap.witness r) (endpoint r) ∧
    odds (itinerary r) = Gap.bound r ∧
    literal r ∉ canonicalTrace (itinerary r) (Gap.witness r) := by
  have all : ∀ i : Fin 9,
      Follows (itinerary i) (Gap.witness i) (endpoint i) ∧
      odds (itinerary i) = Gap.bound i ∧ literal i ∉ canonicalTrace (itinerary i) (Gap.witness i) := by
    decide +kernel
  exact all ⟨r, hr⟩

theorem guarded_of_follows {ps : List Parity} {x y : Nat} (h : Follows ps x y) : Guarded ps x := by
  induction ps generalizing x with
  | nil => trivial
  | cons p ps ih =>
    cases p <;> exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- The attained omission is on one actual guarded canonical rewriting path. -/
theorem attained (r : Nat) (hr : r < 9) :
    Guarded (itinerary r) (Gap.witness r) ∧
    Traced (canonicalTrace (itinerary r) (Gap.witness r))
      (closed (encode (Gap.witness r))) (closed (encode (endpoint r))) ∧
    odds (itinerary r) = Gap.bound r ∧ literal r ∉ canonicalTrace (itinerary r) (Gap.witness r) := by
  obtain ⟨hf,ho,hm⟩ := lower r hr
  exact ⟨guarded_of_follows hf, PowerCliqueTrace.canonicalTrace_traced hf, ho, hm⟩

def fR : Rule := ([f,R], [R])

private theorem noFrSweep (w : Bits) (c : Carry) : fR ∉ (sweep w c).trace := by
  induction w generalizing c with
  | nil => simp [sweep]
  | cons b w ih =>
    simp only [sweep, List.mem_append, List.mem_singleton, not_or]
    refine ⟨ih c, ?_⟩
    cases b <;> cases (sweep w c).carry <;> decide

private theorem noFrOdd (w : Bits) : fR ∉ oddTrace w := by
  simp only [oddTrace, List.mem_append, List.mem_singleton, not_or]
  refine ⟨⟨by decide, noFrSweep w .two⟩, ?_⟩
  cases (sweep w .two).carry <;> decide

private theorem noFrOddWord (k n : Nat) : fR ∉ canonicalTrace (List.replicate k .odd) n := by
  induction k generalizing n with
  | zero => simp [canonicalTrace]
  | succ k ih =>
    rw [List.replicate_succ, canonicalTrace]
    change fR ∉ oddTrace (encode (n/2)) ++ canonicalTrace (List.replicate k .odd) (step n)
    exact fun h => (List.mem_append.mp h).elim (noFrOdd _) (ih _)

private theorem oddFamily (k a : Nat) (ha : 3 ≤ a) :
    Follows (List.replicate k .odd) (2^k*a-1) (3^k*a-1) := by
  induction k generalizing a with
  | zero =>
    simp only [List.replicate_zero, Follows, Nat.pow_zero, Nat.one_mul]
    exact ⟨True.intro, by omega⟩
  | succ k ih =>
    have hp : a ≤ 2^k*a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hd : 2^(k+1)*a = 2*(2^k*a) := by rw [Nat.pow_succ]; ac_rfl
    have ht : 2^k*(3*a) = 3*(2^k*a) := by ac_rfl
    have he : 3^(k+1)*a = 3^k*(3*a) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have ho : (2*(2^k*a)-1)%2=1 := by omega
    have hs : step (2*(2^k*a)-1) = 2^k*(3*a)-1 := by
      simp only [step, ho, Nat.reduceEqDiff, ite_false, ht]; omega
    rw [List.replicate_succ, Follows, hd, he, hs]
    exact ⟨by omega, ho, ih _ (by omega)⟩

/-- Mersenne inputs have arbitrarily long guarded all-odd literal traces omitting fR. -/
theorem mersenne (k : Nat) :
    Follows (List.replicate k .odd) (2^(k+2)-1) (3^k*4-1) ∧
    fR ∉ canonicalTrace (List.replicate k .odd) (2^(k+2)-1) := by
  rw [Nat.pow_add]
  exact ⟨oddFamily k 4 (by decide), noFrOddWord _ _⟩

end GapLowerLiteral

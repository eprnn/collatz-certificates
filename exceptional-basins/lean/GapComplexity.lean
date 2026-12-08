import GapCanonical

namespace GapComplexity
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step)
open PowerCliqueTrace (canonicalTrace)
open GapCanonical (Guarded odds literal)

private theorem half_log (x : Nat) (hx : 2 ≤ x) : x.log2 = (x/2).log2 + 1 := by
  rw [Nat.log2_def, ite_eq_left hx]

private theorem odd_log (x : Nat) (hx : 1 < x) (h : x%2=1) :
    (step x).log2 ≤ x.log2+1 := by
  have pos : 0 < step x := by simp [step,h]; omega
  have le : step x ≤ 2*x := by simp [step,h]; omega
  have h' := (Nat.le_log2 (by omega : 2*x ≠ 0)).2
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt pos)) le)
  rwa [Nat.log2_two_mul (by omega : x ≠ 0)] at h'

theorem shortcut_bound (ps : List Parity) (x : Nat) (g : Guarded ps x) :
    ps.length ≤ x.log2 + 2 * odds ps := by
  induction ps generalizing x with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨large,par,tail⟩ := g
    have h := ih (step x) tail
    cases p with
    | even =>
      have he : x%2=0 := par
      simp only [step,he,ite_true] at h
      rw [half_log x large]
      simp only [List.length_cons,odds]
      omega
    | odd =>
      have ho : x%2=1 := par
      have := odd_log x large ho
      simp only [List.length_cons,odds]
      omega

private theorem encode_length (x : Nat) : (encode x).length = x.log2 := by
  by_cases large : 2 ≤ x
  · have ih := encode_length (x/2)
    rw [encode, ite_eq_left large, List.length_append, ih, half_log x large]
    rfl
  · rw [encode, ite_eq_right large, Nat.log2_def, ite_eq_right large]
    rfl
termination_by x
decreasing_by omega

private theorem sweep_length (u : Bits) (c : Carry) : (sweep u c).trace.length = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [sweep, ih]

private theorem odd_length (x : Nat) (h : 2 ≤ x) :
    (oddTrace (encode (x/2))).length = x.log2+1 := by
  simp [oddTrace, sweep_length, encode_length, half_log x h, Nat.add_comm]

/-- Every arithmetic trace using a odd steps has at most
(a+1) floor(log2 x) + a(a+3)/2 literal rewriting steps. -/
theorem literal_length_bound (ps : List Parity) (x : Nat) (g : Guarded ps x) :
    2*(canonicalTrace ps x).length ≤ 2*(odds ps+1)*x.log2 + odds ps*(odds ps+3) := by
  induction ps generalizing x with
  | nil => simp [canonicalTrace,odds]
  | cons p ps ih =>
    obtain ⟨large,par,tail⟩ := g
    have h := ih (step x) tail
    cases p with
    | even =>
      have he : x%2=0 := par
      have st : step x=x/2 := by simp [step,he]
      change 2*([([f,R],[R])] ++ canonicalTrace ps (step x)).length ≤ _
      simp only [List.length_append, List.length_singleton]
      rw [st] at h
      rw [st,odds,half_log x large]
      simp only [Nat.mul_add,Nat.mul_one] at h ⊢
      omega
    | odd =>
      have ho : x%2=1 := par
      have grow := Nat.mul_le_mul_left (2*(odds ps+1)) (odd_log x large ho)
      have bound := Nat.le_trans h (Nat.add_le_add_right grow (odds ps*(odds ps+3)))
      change 2*(oddTrace (encode (x/2)) ++ canonicalTrace ps (step x)).length ≤ _
      rw [List.length_append, odd_length x large, odds]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at bound ⊢
      omega

theorem omitted_rule_complexity (r : Nat) (hr : r < 9) (ps : List Parity) (x : Nat)
    (g : Guarded ps x) (miss : literal r ∉ canonicalTrace ps x) :
    ps.length ≤ x.log2 + 14 ∧ (canonicalTrace ps x).length ≤ 8*x.log2 + 35 := by
  have a := GapCanonical.missing_rule_bound r hr ps x g miss
  have seven : ∀ i : Fin 9, Gap.bound i ≤ 7 := by decide +kernel
  have b : Gap.bound r ≤ 7 := seven ⟨r,hr⟩
  have t := shortcut_bound ps x g
  have u := literal_length_bound ps x g
  have m := Nat.mul_le_mul_right x.log2 (by omega : 2*(odds ps+1) ≤ 16)
  have n := Nat.mul_le_mul (by omega : odds ps ≤ 7) (by omega : odds ps+3 ≤ 10)
  constructor <;> omega

end GapComplexity

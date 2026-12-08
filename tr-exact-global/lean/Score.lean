import Conversion

namespace ClosedFR

/-- Split positive n into its two-adic exponent and odd part. At zero return (0,0). -/
def dyadic (n : Nat) : Nat × Nat :=
  if h : 0<n ∧ n%2=0 then
    let p:=dyadic (n/2)
    (p.1+1,p.2)
  else (0,n)
termination_by n

theorem dyadic_spec (n : Nat) (hn : 0<n) : n=2^(dyadic n).1*(dyadic n).2 ∧ (dyadic n).2%2=1 := by
  rw [dyadic]; split
  next h =>
    dsimp only
    obtain ⟨eq,odd⟩:=dyadic_spec (n/2) (by omega)
    refine ⟨?_,odd⟩
    rw [Nat.pow_succ,show 2^(dyadic (n/2)).1*2*(dyadic (n/2)).2 = 2*(2^(dyadic (n/2)).1*(dyadic (n/2)).2) by ac_rfl,←eq]
    omega
  next h => simp; omega
termination_by n

def oddScore (n : Nat) := if n≤1 then 0 else tail (dyadic (n+1)).1 (dyadic (n+1)).2

theorem oddScore_spec (n : Nat) : OddCost n (oddScore n) := by
  unfold oddScore; split
  next h => exact .stop (.inl h)
  next h =>
    obtain ⟨e,par⟩ := dyadic_spec (n+1) (by omega)
    have v : 2^(dyadic (n+1)).1*(dyadic (n+1)).2-1=n := by omega
    have a:=tail_runs (dyadic (n+1)).1 (dyadic (n+1)).2 par (by omega)
    rwa [v] at a

/-- Total cost of scanning mixed digits into binary and exhausting the odd-only right rule. -/
def score (w : List Digit) := prep w + oddScore (value w)

theorem champion_score (m : Nat) (hm : 0<m) :
    score (starWord m) = prep (starWord m) + tail (exponent m) 1 := by
  rw [score,(star_spec m).2.2,oddCost_unique (oddScore_spec _) (star_run hm)]

theorem score_strict (w : List Digit) (hw : 0<w.length) (other : w≠starWord w.length) :
    score w < score (starWord w.length) := by
  rw [champion_score _ hw]
  exact score_max w (oddScore_spec _) hw other

theorem unique_maximum (m : Nat) (hm : 0<m) (w : List Digit) (len : w.length=m) :
    score w ≤ score (starWord m) ∧ (score w = score (starWord m) ↔ w=starWord m) := by
  by_cases same : w=starWord m
  · simp [same]
  · have h := score_strict w (by omega) (by simpa [len] using same)
    rw [len] at h; exact ⟨Nat.le_of_lt h,iff_of_false (Nat.ne_of_lt h) same⟩

/-- Regression against the independent mixed-word dynamic program, payload lengths 0 through 14. -/
theorem small_maxima : (List.range 15).map (fun m => score (starWord m)) =
    [0,6,25,40,78,103,161,231,272,362,412,521,643,709,850] := by decide +kernel

end ClosedFR

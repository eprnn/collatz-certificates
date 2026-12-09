import HPadArithmetic
import HPadIdentity
import HPadOrbit
import HPadRewrite

namespace CollatzH.Pad

/-- Counted suffix-only realization, then lift after an arbitrary fixed head.
It also covers zero repetitions, by reflexivity. -/
theorem h11_counted {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) (k : ℕ) :
    RewritingClaim q j k := by
  let bs := repeatWord k (B q)
  let hist := repeatWord (k*period q) (cycleHistory q)
  have hw : bs.length = bitWidth hist := by
    simp only [bs, hist, repeatWord_length, B, bitsOf_length, bitWidth_cycles,
      binWidth, Nat.mul_assoc]
  have hv : (S q (j+k)).length = (S q j).length + tritWidth hist := by
    simp only [S, hist, tritsOf_length, tritWidth_cycles, ternWidth, Nat.add_mul, Nat.mul_assoc]
  have h := realizeHistory bs (S q j) (S q (j+k)) hist hw hv (runs_on_pads hq hj k)
  have ha : hist.count .a = k*period q := count_a_cycles .. 
  have hb : hist.count .b = k*q*period q := (count_b_cycles ..).trans (by ac_rfl)
  rw [ha, hb] at h
  exact ⟨_, h, fun pre => Counted.prepend pre h⟩

/-- Parts (1)–(3) of Lemma H-1.1 at every pad parameter allowed by the paper. -/
theorem h11 {N q : ℕ} (hq : 3 ≤ q) (hN : N ≤ q) :
    ArithmeticClaim q N ∧ ∀ j, 1 ≤ j →
      SpellingClaim q j ∧ ∀ k, 1 ≤ k → RewritingClaim q j k :=
  ⟨h11_arithmetic hq hN, fun _ hj =>
    ⟨h11_spelling hq hj, fun k _ => h11_counted hq hj k⟩⟩

#print axioms h11_counted
#print axioms h11

end CollatzH.Pad

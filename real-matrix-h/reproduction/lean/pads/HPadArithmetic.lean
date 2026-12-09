import HPadOrder
import HPadSpec

namespace CollatzH.Pad

theorem h11_arithmetic {q N : ℕ} (hq : 3 ≤ q) (hN : N ≤ q) :
    ArithmeticClaim q N := by
  have hn := num_eq hq
  have hd := denom_large hq hN
  have hp : 0 < 2^N := Nat.pow_pos (by decide)
  exact ⟨denom_coprime_six hq, by rw [hn, Nat.add_sub_cancel_left], k0_coprime hq, by omega,
    period_ge_two hq, tern_large hq hN, bin_large hq hN, (order_eq hq).symm⟩

#print axioms h11_arithmetic

end CollatzH.Pad

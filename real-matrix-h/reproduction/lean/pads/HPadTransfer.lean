import HPadSpec
import HPadSpelling
import HPadFloor

namespace CollatzH.Pad

/-- Concatenating the binary prefix preserves the same remainder k0. -/
theorem repeat_B_exact {q : ℕ} (hq : 3 ≤ q) (k : ℕ) :
    denom q * offsetBits (repeatWord k (B q)) + k0 q =
      k0 q * 2^(k * binWidth q) := by
  induction k with
  | zero => simp [repeatWord, offsetBits]
  | succ k ih =>
    rw [repeatWord, offsetBits_append, repeatWord_length]
    have hb : offsetBits (B q) = bVal q := offsetBits_bitsOf _ _ (b_lt hq)
    have hlen : (B q).length = binWidth q := bitsOf_length .. 
    rw [hb, hlen, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, ih,
      ← Nat.add_mul, b_exact hq, Nat.succ_mul, pow_add]
    ac_rfl

/-- Combine the boundary remainder identities before invoking any rewrite. -/
theorem transfer_identities {d a b z c c' h t u : ℕ}
    (hb : d * b + h = h * a) (hc : d * c + u = h * z)
    (hc' : d * c' + u = h * (t * z)) :
    d * (z*b + c) + u = a * (z*h) ∧ d*c' + u = t * (z*h) := by
  constructor
  · calc
      d * (z*b+c) + u = (d*b)*z + (d*c+u) := by rw [Nat.mul_add]; ac_rfl
      _ = (d*b+h)*z := by rw [hc, Nat.add_mul]
      _ = a*(z*h) := by rw [hb]; ac_rfl
  · rw [hc']; ac_rfl

end CollatzH.Pad

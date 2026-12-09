module
public import HPadBounds
import Mathlib.Tactic.IntervalCases

/-! The two pad bases have the same residue and hence the same multiplicative order.
The residue differs from one, so two base blocks already give lower bounds for the pads. -/
@[expose] public section
namespace CollatzH.Pad

private theorem base_eq {q : ℕ} (hq : 3 ≤ q) :
    ((2 ^ beta q : ℕ) : ZMod (denom q)) = ((3 ^ tau q : ℕ) : ZMod (denom q)) := by
  apply (ZMod.natCast_eq_natCast_iff ..).2
  rw [← denom_add_pow hq]
  simp [Nat.ModEq]

theorem order_eq {q : ℕ} (hq : 3 ≤ q) :
    orderOf ((2 ^ beta q : ℕ) : ZMod (denom q)) = period q := by
  unfold period
  rw [base_eq hq]

private theorem bin_ne_one {q : ℕ} (hq : 3 ≤ q) :
    ((2 ^ beta q : ℕ) : ZMod (denom q)) ≠ 1 := by
  intro h
  have hm := (ZMod.natCast_eq_natCast_iff' (2 ^ beta q) 1 (denom q)).1 (by simpa using h)
  by_cases h9 : 9 ≤ q
  · have hb := denom_large9 h9
    have hone : 1 < 2 ^ beta q := Nat.one_lt_pow (by simp [beta]) (by decide)
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : 1 < denom q)] at hm
    omega
  · have h8 : q ≤ 8 := by omega
    interval_cases q <;> exact absurd hm (by decide)

theorem period_ge_two {q : ℕ} (hq : 3 ≤ q) : 2 ≤ period q := by
  have hd : 2 ^ 1 ≤ denom q := denom_large hq (by omega)
  let : NeZero (denom q) := ⟨by omega⟩
  have hc : Nat.Coprime 2 (denom q) :=
    (denom_coprime_six hq).symm.coprime_dvd_left (by decide : 2 ∣ 6)
  have hu := (ZMod.isUnit_iff_coprime (2 ^ beta q) (denom q)).2 (hc.pow_left _)
  have hp := hu.isOfFinOrder.orderOf_pos
  have hn := mt orderOf_eq_one_iff.mp (bin_ne_one hq)
  rw [← order_eq hq]
  omega

theorem tern_mod {q : ℕ} (_hq : 3 ≤ q) : 3 ^ ternWidth q ≡ 1 [MOD denom q] := by
  apply (ZMod.natCast_eq_natCast_iff ..).1
  unfold ternWidth
  rw [Nat.mul_comm, pow_mul, Nat.cast_pow, Nat.cast_one]
  exact pow_orderOf_eq_one _

theorem bin_mod {q : ℕ} (hq : 3 ≤ q) : 2 ^ binWidth q ≡ 1 [MOD denom q] := by
  apply (ZMod.natCast_eq_natCast_iff ..).1
  unfold binWidth
  rw [Nat.mul_comm, pow_mul, Nat.cast_pow, Nat.cast_one, ← order_eq hq]
  exact pow_orderOf_eq_one _

theorem tern_large {q N : ℕ} (hq : 3 ≤ q) (hN : N ≤ q) :
    denom q * 2 ^ N < 3 ^ ternWidth q := by
  apply lt_of_lt_of_le (sq_tri_large hq hN)
  rw [← pow_mul, Nat.mul_comm, ternWidth]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (period_ge_two hq))

theorem bin_large {q N : ℕ} (hq : 3 ≤ q) (hN : N ≤ q) :
    denom q * 2 ^ N < 2 ^ binWidth q := by
  apply lt_of_lt_of_le (sq_bin_large hq hN)
  rw [← pow_mul, Nat.mul_comm, binWidth]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (period_ge_two hq))

end CollatzH.Pad

module
public import HPadNumbers

public section

namespace CollatzH.Pad

private theorem tri_9 (q : Nat) : 3 ^ tau q = 3 * 9 ^ q := by
  rw [tau, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]

private theorem bin_8 (q : Nat) : 2 ^ beta q = 4 * 8 ^ q := by
  rw [beta, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]

private theorem gap_at_three (n : Nat) : 4 * 8 ^ (3+n) + 2 ^ (3+n) ≤ 3 * 9 ^ (3+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.add_succ, Nat.pow_succ] at *
    omega

private theorem gap_at_nine (n : Nat) : 8 * 8 ^ (9+n) < 3 * 9 ^ (9+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.add_succ, Nat.pow_succ] at *
    omega

private theorem gap {q : Nat} (hq : 3 ≤ q) : 2 ^ beta q + 2 ^ q ≤ 3 ^ tau q := by
  rw [bin_8, tri_9]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact gap_at_three n

theorem denom_add_pow {q : Nat} (hq : 3 ≤ q) : denom q + 2 ^ beta q = 3 ^ tau q := by
  apply Nat.sub_add_cancel
  exact Nat.le_trans (Nat.le_add_right ..) (gap hq)

theorem num_eq {q : Nat} (hq : 3 ≤ q) : num q = denom q + 9 ^ q := by
  have h := denom_add_pow hq
  rw [bin_8, tri_9] at h
  have h89 := Nat.pow_le_pow_left (show 8 ≤ 9 by decide) q
  unfold num
  omega

theorem denom_large {q N : Nat} (hq : 3 ≤ q) (hN : N ≤ q) : 2 ^ N ≤ denom q := by
  have h := gap hq
  have e := denom_add_pow hq
  have m := Nat.pow_le_pow_right (show 0 < 2 by decide) hN
  omega

theorem denom_large9 {q : Nat} (hq : 9 ≤ q) : 2 ^ beta q < denom q := by
  have e := denom_add_pow (q := q) (by omega)
  rw [bin_8, tri_9] at e
  rw [bin_8]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := gap_at_nine n
  omega

private theorem denom_coprime_two_three {q : Nat} (hq : 3 ≤ q) :
    (denom q).Coprime 2 ∧ (denom q).Coprime 3 := by
  have hle : 2 ^ beta q ≤ 3 ^ tau q := Nat.le_trans (Nat.le_add_right ..) (gap hq)
  have d2 : 2 ∣ 2 ^ beta q := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ beta q by unfold beta; omega)
  have d3 : 3 ∣ 3 ^ tau q := by
    simpa using Nat.pow_dvd_pow 3 (show 1 ≤ tau q by unfold tau; omega)
  constructor
  · unfold denom Nat.Coprime
    rw [Nat.gcd_sub_right_left_of_dvd 2 hle d2]
    exact (show Nat.Coprime 3 2 by decide).pow_left _
  · unfold denom Nat.Coprime
    rw [Nat.gcd_sub_left_left_of_dvd 3 hle d3]
    exact (show Nat.Coprime 2 3 by decide).pow_left _

theorem denom_coprime_six {q : Nat} (hq : 3 ≤ q) : (denom q).Coprime 6 := by
  obtain ⟨h2,h3⟩ := denom_coprime_two_three hq
  exact h2.mul_right h3

theorem k0_coprime {q : Nat} (hq : 3 ≤ q) : (k0 q).Coprime (denom q) := by
  have h3 := (denom_coprime_two_three hq).2
  have h9 : (denom q).Coprime 9 := h3.mul_right h3
  unfold Nat.Coprime k0
  rw [← Nat.gcd_rec, num_eq hq, Nat.gcd_self_add_right]
  exact h9.pow_right q

theorem sq_bin_large {q N : Nat} (hq : 3 ≤ q) (hN : N ≤ q) :
    denom q * 2 ^ N < (2 ^ beta q) ^ 2 := by
  have h9 := Nat.pow_le_pow_left (show 9 ≤ 16 by decide) q
  have upper : denom q ≤ 2 ^ (4*q+2) := by
    have e := denom_add_pow hq
    rw [tri_9] at e
    rw [Nat.pow_add, Nat.pow_mul]
    change denom q ≤ 16 ^ q * 4
    calc
      denom q ≤ 3 * 9 ^ q := e ▸ Nat.le_add_right ..
      _ ≤ 4 * 16 ^ q := Nat.mul_le_mul (by decide) h9
      _ = _ := Nat.mul_comm ..
  calc
    denom q * 2 ^ N ≤ 2 ^ (4*q+2) * 2 ^ N := Nat.mul_le_mul_right _ upper
    _ = 2 ^ (4*q+2+N) := (Nat.pow_add ..).symm
    _ < 2 ^ (beta q * 2) := Nat.pow_lt_pow_of_lt (by decide) (by unfold beta; omega)
    _ = _ := Nat.pow_mul ..

theorem sq_tri_large {q N : Nat} (hq : 3 ≤ q) (hN : N ≤ q) :
    denom q * 2 ^ N < (3 ^ tau q) ^ 2 := by
  have e := denom_add_pow hq
  exact Nat.lt_of_lt_of_le (sq_bin_large hq hN) (Nat.pow_le_pow_left (by omega) 2)

end CollatzH.Pad

module
public import HPadOrder

/-! A closed radix block has value `⌊z k / d⌋` when `z ≡ 1 [MOD d]`.
Here `z` is the radix raised to the width of the block. -/
public section
namespace CollatzH.Pad

theorem prefix_exact {k z d : ℕ} (hz : 0 < z) (hm : z ≡ 1 [MOD d]) :
    d * (k * (z - 1) / d) + k = k * z := by
  have hdvd : d ∣ k * (z-1) := dvd_mul_of_dvd_right hm.symm.dvd' k
  rw [Nat.mul_comm d, Nat.div_mul_cancel hdvd]
  calc
    k * (z-1) + k = k * ((z-1)+1) := (Nat.mul_succ ..).symm
    _ = _ := by rw [Nat.sub_add_cancel hz]

theorem prefix_floor {k z d : ℕ} (hk : k < d) (hz : 0 < z) (hm : z ≡ 1 [MOD d]) :
    k * (z-1) / d = (z*k) / d := by
  have h := prefix_exact (k := k) hz hm
  rw [Nat.mul_comm z k, ← h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]

theorem prefix_lt {k z d : ℕ} (hk : k < d) (hz : 0 < z) (hm : z ≡ 1 [MOD d]) :
    k * (z-1) / d < z := by
  rw [prefix_floor hk hz hm, Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.mul_lt_mul_of_pos_left hk hz

theorem k0_pos {q : ℕ} (hq : 3 ≤ q) : 0 < k0 q := by
  have h := k0_coprime hq
  have hd : 2^1 ≤ denom q := denom_large hq (by omega)
  by_contra! hz
  rw [show k0 q = 0 by omega, Nat.coprime_zero_left] at h
  omega

theorem k0_lt {q : ℕ} (hq : 3 ≤ q) : k0 q < denom q := by
  have hd : 2^1 ≤ denom q := denom_large hq (by omega)
  exact Nat.mod_lt _ (by omega)

theorem p_exact {q : ℕ} (hq : 3 ≤ q) :
    denom q * pVal q + k0 q = k0 q * 3^(ternWidth q) :=
  prefix_exact (Nat.pow_pos (by decide)) (tern_mod hq)

theorem b_exact {q : ℕ} (hq : 3 ≤ q) :
    denom q * bVal q + k0 q = k0 q * 2^(binWidth q) :=
  prefix_exact (Nat.two_pow_pos _) (bin_mod hq)

theorem p_floor {q : ℕ} (hq : 3 ≤ q) :
    pVal q = (3^(ternWidth q) * k0 q) / denom q :=
  prefix_floor (k0_lt hq) (Nat.pow_pos (by decide)) (tern_mod hq)

theorem b_floor {q : ℕ} (hq : 3 ≤ q) :
    bVal q = (2^(binWidth q) * k0 q) / denom q :=
  prefix_floor (k0_lt hq) (Nat.two_pow_pos _) (bin_mod hq)

theorem p_lt {q : ℕ} (hq : 3 ≤ q) : pVal q < 3^(ternWidth q) :=
  prefix_lt (k0_lt hq) (Nat.pow_pos (by decide)) (tern_mod hq)

theorem b_lt {q : ℕ} (hq : 3 ≤ q) : bVal q < 2^(binWidth q) :=
  prefix_lt (k0_lt hq) (Nat.two_pow_pos _) (bin_mod hq)

end CollatzH.Pad

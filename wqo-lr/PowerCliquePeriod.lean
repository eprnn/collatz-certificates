/- A positive odd modulus has a positive period for powers of two. -/
namespace PowerCliquePeriod

private theorem residueCollision (D : Nat) (positive : 0 < D) :
    ∃ i j, i < j ∧ j ≤ D ∧ 2 ^ i % D = 2 ^ j % D := by
  classical
  by_cases collision : ∃ i j, i < j ∧ j ≤ D ∧ 2 ^ i % D = 2 ^ j % D
  · exact collision
  let residues := (List.range (D + 1)).map (fun i => 2 ^ i % D)
  have length : residues.length = D + 1 := by simp [residues]
  have noDuplicates : residues.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj equal
    have same : 2 ^ i % D = 2 ^ j % D := by simpa [residues] using equal
    by_cases forward : i < j
    · exact (collision ⟨i, j, forward, by omega, same⟩).elim
    by_cases backward : j < i
    · exact (collision ⟨j, i, backward, by omega, same.symm⟩).elim
    omega
  have subset : residues ⊆ List.range D := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact List.mem_range.mpr (Nat.mod_lt _ positive)
  have impossible := noDuplicates.length_le_of_subset subset
  simp only [length, List.length_range] at impossible
  omega

private theorem cancelPower (D k n : Nat) (odd : D % 2 = 1)
    (divides : D ∣ 2 ^ k * n) : D ∣ n := by
  have coprime : D.gcd 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 2 D, odd]
    decide
  induction k with
  | zero => simpa using divides
  | succ k ih =>
    apply ih
    have doubled : D ∣ 2 * (2 ^ k * n) := by
      simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] using divides
    have canceled := (Nat.dvd_gcd_mul_iff_dvd_mul (k := D) (n := 2)).mpr doubled
    simpa only [coprime, Nat.one_mul] using canceled

/-- Among the first D+1 powers, two have the same residue. Oddness permits
cancellation of the smaller power and gives a period in the range [1,D]. -/
theorem existsPositivePeriodBounded (D : Nat) (positive : 0 < D) (odd : D % 2 = 1) :
    ∃ p, 0 < p ∧ p ≤ D ∧ D ∣ 2 ^ p - 1 := by
  obtain ⟨i, j, ij, bound, collision⟩ := residueCollision D positive
  have difference : D ∣ 2 ^ j - 2 ^ i := by
    refine ⟨2 ^ j / D - 2 ^ i / D, ?_⟩
    have big := Nat.mod_add_div (2 ^ j) D
    have small := Nat.mod_add_div (2 ^ i) D
    rw [collision] at small
    calc
      2 ^ j - 2 ^ i =
          (2 ^ j % D + D * (2 ^ j / D)) - (2 ^ j % D + D * (2 ^ i / D)) :=
        congr (congrArg Nat.sub big.symm) small.symm
      _ = D * (2 ^ j / D - 2 ^ i / D) := by rw [Nat.add_sub_add_left, Nat.mul_sub]
  refine ⟨j - i, by omega, by omega, cancelPower D i (2 ^ (j - i) - 1) odd ?_⟩
  rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ij)]
  exact difference

theorem existsPositivePeriod (D : Nat) (positive : 0 < D) (odd : D % 2 = 1) :
    ∃ p, 0 < p ∧ D ∣ 2 ^ p - 1 := by
  obtain ⟨p, hp, _, period⟩ := existsPositivePeriodBounded D positive odd
  exact ⟨p, hp, period⟩

/-- The gap used by the power-orbit construction supplies its own period. -/
theorem existsLiftPeriod (r v : Nat) (gap : 2 ^ (r + v) < 3 ^ r) :
    ∃ p, 0 < p ∧ (3 ^ r - 2 ^ (r + v)) ∣ 2 ^ p - 1 := by
  have exponentPositive : 0 < r + v := by
    by_cases zero : r + v = 0
    · have rzero : r = 0 := by omega
      rw [zero, rzero] at gap
      exact ((by decide : ¬ ((2 : Nat) ^ 0 < 3 ^ 0)) gap).elim
    · omega
  have threeOdd : 3 ^ r % 2 = 1 := by rw [Nat.pow_mod]; simp
  have twoEven : 2 ^ (r + v) % 2 = 0 := by
    rw [Nat.pow_mod]
    simp [Nat.zero_pow exponentPositive]
  have sum : (3 ^ r - 2 ^ (r + v)) + 2 ^ (r + v) = 3 ^ r :=
    Nat.sub_add_cancel (Nat.le_of_lt gap)
  have parity := congrArg (· % 2) sum
  change ((3 ^ r - 2 ^ (r + v)) + 2 ^ (r + v)) % 2 = 3 ^ r % 2 at parity
  rw [Nat.add_mod, twoEven, threeOdd, Nat.add_zero, Nat.mod_mod] at parity
  exact existsPositivePeriod _ (Nat.sub_pos_of_lt gap) parity

end PowerCliquePeriod

/-! Finite parity-prefix rigidity and a certified return test for shortcut Collatz. -/
namespace CollatzParityReturn

def shortcut (n : Nat) : Nat := if n % 2 = 0 then n/2 else (3*n+1)/2

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => orbit k (shortcut n)

def parityBits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => n%2 :: parityBits k (shortcut n)

theorem parityBits_length (k n : Nat) : (parityBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityBits, ih]

theorem parityBits_append (k l n : Nat) :
    parityBits (k+l) n = parityBits k n ++ parityBits l (orbit k n) := by
  induction k generalizing n with
  | zero => simp [orbit, parityBits]
  | succ k ih => simp [Nat.succ_add, orbit, parityBits, ih]

private theorem common_parity_difference (m n : Nat) (h : m%2 = n%2) :
    2*((shortcut m : Int) - (shortcut n : Int)) =
      (if m%2 = 0 then 1 else 3) * ((m : Int) - (n : Int)) := by
  by_cases hm : m%2 = 0
  · have hn : n%2 = 0 := h ▸ hm
    simp only [shortcut, ite_eq_left hm, ite_eq_left hn, Int.one_mul]
    omega
  · have hn : n%2 ≠ 0 := by omega
    simp only [shortcut, ite_eq_right hm, ite_eq_right hn]
    omega

private theorem powTwo_dvd_cancel_three (k : Nat) (z : Int)
    (h : (2:Int)^k ∣ 3*z) : (2:Int)^k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    obtain ⟨q,hq⟩ := h
    rw [Int.pow_succ, Int.mul_comm ((2:Int)^k) 2, Int.mul_assoc] at hq
    have hz : z = 2*(z/2) := by omega
    have hd : (2:Int)^k ∣ 3*(z/2) := ⟨q,by omega⟩
    obtain ⟨r,hr⟩ := ih (z/2) hd
    refine ⟨r,?_⟩
    rw [hz,hr,Int.pow_succ,Int.mul_comm ((2:Int)^k) 2,Int.mul_assoc]

private theorem parity_divisibility (k m n : Nat) (h : parityBits k m = parityBits k n) :
    (2:Int)^k ∣ (m : Int) - (n : Int) := by
  induction k generalizing m n with
  | zero => simp
  | succ k ih =>
    have ⟨hhead,htail⟩ := List.cons.inj h
    obtain ⟨q,hq⟩ := ih (shortcut m) (shortcut n) htail
    have hd := common_parity_difference m n hhead
    rw [hq] at hd
    by_cases hm : m % 2 = 0
    · simp only [ite_eq_left hm, Int.one_mul] at hd
      exact ⟨q, by rw [← hd, Int.pow_succ, Int.mul_comm ((2:Int)^k) 2, Int.mul_assoc]⟩
    · simp only [ite_eq_right hm] at hd
      apply powTwo_dvd_cancel_three
      exact ⟨q, by rw [← hd, Int.pow_succ, Int.mul_comm ((2:Int)^k) 2, Int.mul_assoc]⟩

/-- Identical initial k parity bits identify the same residue modulo 2^k. -/
theorem parity_prefix_congruence (k m n : Nat) (h : parityBits k m = parityBits k n) :
    m % 2^k = n % 2^k := by
  have hd := parity_divisibility k m n h
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  have hpow : ((2^k : Nat) : Int) = (2:Int)^k := by
    rw [Int.natCast_pow]
    rfl
  apply Int.ofNat_inj.mp
  simpa only [Int.natCast_emod, hpow] using he

/-- Below the modulus, a parity prefix identifies the initial state uniquely. -/
theorem parity_prefix_identifies (k m n : Nat) (hm : m < 2^k) (hn : n < 2^k)
    (h : parityBits k m = parityBits k n) : m = n := by
  have he := parity_prefix_congruence k m n h
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at he

private theorem step_growth_bound (n : Nat) : 2*(shortcut n+1) ≤ 3*(n+1) := by
  unfold shortcut
  split <;> omega

/-- The bound holds even at zero. No assumptions on the parity pattern
or on contraction or expansion are needed. -/
theorem orbit_growth_bound (j n : Nat) : 2^j*(orbit j n+1) ≤ 3^j*(n+1) := by
  induction j generalizing n with
  | zero => simp [orbit]
  | succ j ih =>
    have h1 := Nat.mul_le_mul_left 2 (ih (shortcut n))
    have h2 := Nat.mul_le_mul_left (3^j) (step_growth_bound n)
    rw [Nat.mul_left_comm 2 (3^j)] at h1
    have h3 := Nat.le_trans h1 h2
    simpa only [orbit, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2^j) 2,
      Nat.mul_left_comm 2 (2^j)] using h3

/-- If the next k parity bits repeat the first k, the stated numerical
threshold forces an exact return to the initial state at time k. -/
theorem repeated_prefix_return (k n : Nat)
    (h : parityBits k n = parityBits k (orbit k n))
    (threshold : 4^k > 3^k*(n+1)) : orbit k n = n := by
  have hp : (2^k : Nat) ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  have h4 : 4^k = 2^k*2^k := by rw [← Nat.mul_pow]
  rw [h4] at threshold
  have hn := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (n+1) hp) threshold)
  have ho := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (orbit_growth_bound k n) threshold)
  exact (parity_prefix_identifies k n (orbit k n) (by omega) (by omega) h).symm

/-- Executable parity-word form of the return test. The square must be
a prefix starting at the same state n used in the threshold. -/
theorem word_square_return (n : Nat) (W : List Nat)
    (square : parityBits (W.length+W.length) n = W ++ W)
    (threshold : 4^W.length > 3^W.length*(n+1)) : orbit W.length n = n := by
  rw [parityBits_append] at square
  obtain ⟨hl,hr⟩ := List.append_inj square (parityBits_length _ _)
  exact repeated_prefix_return W.length n (hl.trans hr.symm) threshold

/-- A positive initial state whose tested square certifies a return.
This does not assert that four is the least period. -/
example : orbit 4 2 = 2 :=
  word_square_return 2 [0,1,0,1] (by decide) (by decide)

#print axioms parity_prefix_congruence
#print axioms orbit_growth_bound
#print axioms word_square_return
end CollatzParityReturn

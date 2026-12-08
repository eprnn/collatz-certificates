/-! Arbitrarily long finite compatible trains of four O blocks and three OOE
blocks along one positive shortcut Collatz orbit. -/
namespace CollatzResonanceTrain

def shortcut (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => shortcut (orbit k n)

theorem orbit_add (k l n : Nat) : orbit (k+l) n = orbit l (orbit k n) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Nat.add_succ]
    change shortcut (orbit (k+l) n) = shortcut (orbit l (orbit k n))
    rw [ih]

/-- An exact valuation test includes nondivisibility by the next power. -/
def exactVal (n v : Nat) : Prop := n % (2^(v+1)) = 2^v

def O (n v : Nat) : Prop := n % 2 = 1 ∧ exactVal (n+1) v
def B (n v : Nat) : Prop := n % 8 = 3 ∧ exactVal (n+5) v

theorem O_step (n v : Nat) (h : O n v) : orbit 1 n = (3*n+1)/2 := by
  simp [orbit, shortcut, show n % 2 ≠ 0 by have := h.1; omega]

theorem B_step (n v : Nat) (h : B n v) : orbit 3 n = (9*n+5)/8 := by
  have hb := h.1
  have h0 : n % 2 ≠ 0 := by omega
  have h1 : ((3*n+1)/2) % 2 ≠ 0 := by omega
  have h2 : ((3*((3*n+1)/2)+1)/2) % 2 = 0 := by omega
  have e0 : shortcut n = (3*n+1)/2 := by rw [shortcut, ite_eq_right h0]
  have e1 : shortcut ((3*n+1)/2) = (3*((3*n+1)/2)+1)/2 := by
    rw [shortcut, ite_eq_right h1]
  have e2 : shortcut ((3*((3*n+1)/2)+1)/2) = ((3*((3*n+1)/2)+1)/2)/2 := by
    rw [shortcut, ite_eq_left h2]
  change shortcut (shortcut (shortcut n)) = _
  rw [e0,e1,e2]
  omega

/-- The order of the costs in one period. The last O and last B have
exact costs 3 and 5, followed respectively by costs 11 and 6. -/
structure Period (n : Nat) : Prop where
  o0 : O n 6
  o1 : O (orbit 1 n) 5
  o2 : O (orbit 2 n) 4
  o3 : O (orbit 3 n) 3
  b0 : B (orbit 4 n) 11
  b1 : B (orbit 7 n) 8
  b2 : B (orbit 10 n) 5
  growth : ∀ j, 0 < j → j ≤ 13 → n < orbit j n
  affine : 8192 * orbit 13 n = 59049 * n + 64745

private theorem residue_period (z : Nat) : Period (65536*z+21439) := by
  let n := 65536*z+21439
  have a0 : orbit 0 n = 65536*z+21439 := rfl
  have a1 : orbit 1 n = 98304*z+32159 := by
    change shortcut (orbit 0 n) = _
    rw [a0]
    have h : (65536*z+21439) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a2 : orbit 2 n = 147456*z+48239 := by
    change shortcut (orbit 1 n) = _
    rw [a1]
    have h : (98304*z+32159) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a3 : orbit 3 n = 221184*z+72359 := by
    change shortcut (orbit 2 n) = _
    rw [a2]
    have h : (147456*z+48239) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a4 : orbit 4 n = 331776*z+108539 := by
    change shortcut (orbit 3 n) = _
    rw [a3]
    have h : (221184*z+72359) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a5 : orbit 5 n = 497664*z+162809 := by
    change shortcut (orbit 4 n) = _
    rw [a4]
    have h : (331776*z+108539) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a6 : orbit 6 n = 746496*z+244214 := by
    change shortcut (orbit 5 n) = _
    rw [a5]
    have h : (497664*z+162809) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a7 : orbit 7 n = 373248*z+122107 := by
    change shortcut (orbit 6 n) = _
    rw [a6]
    have h : (746496*z+244214) % 2 = 0 := by omega
    rw [shortcut, ite_eq_left h]
    omega
  have a8 : orbit 8 n = 559872*z+183161 := by
    change shortcut (orbit 7 n) = _
    rw [a7]
    have h : (373248*z+122107) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a9 : orbit 9 n = 839808*z+274742 := by
    change shortcut (orbit 8 n) = _
    rw [a8]
    have h : (559872*z+183161) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a10 : orbit 10 n = 419904*z+137371 := by
    change shortcut (orbit 9 n) = _
    rw [a9]
    have h : (839808*z+274742) % 2 = 0 := by omega
    rw [shortcut, ite_eq_left h]
    omega
  have a11 : orbit 11 n = 629856*z+206057 := by
    change shortcut (orbit 10 n) = _
    rw [a10]
    have h : (419904*z+137371) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a12 : orbit 12 n = 944784*z+309086 := by
    change shortcut (orbit 11 n) = _
    rw [a11]
    have h : (629856*z+206057) % 2 ≠ 0 := by omega
    rw [shortcut, ite_eq_right h]
    omega
  have a13 : orbit 13 n = 472392*z+154543 := by
    change shortcut (orbit 12 n) = _
    rw [a12]
    have h : (944784*z+309086) % 2 = 0 := by omega
    rw [shortcut, ite_eq_left h]
    omega
  change Period n
  constructor
  · change O (orbit 0 n) 6
    rw [a0]
    unfold O exactVal
    omega
  · rw [a1]
    unfold O exactVal
    omega
  · rw [a2]
    unfold O exactVal
    omega
  · rw [a3]
    unfold O exactVal
    omega
  · rw [a4]
    unfold B exactVal
    omega
  · rw [a7]
    unfold B exactVal
    omega
  · rw [a10]
    unfold B exactVal
    omega
  · intro j hlo hhi
    have hc : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨
        j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13] <;> dsimp [n] <;> omega
  · rw [a13]
    dsimp [n]
    omega

private theorem residue_of_multiple {n q : Nat} (h : 50857*n+64745 = 65536*q) :
    n = 65536*(n/65536)+21439 := by
  have hmul := congrArg (15769 * ·) h
  have hlinear : 15769*(50857*n+64745) =
      65536*(12237*n+15578) + (n+44097) := by omega
  rw [hlinear, ← Nat.mul_assoc, Nat.mul_comm 15769 65536, Nat.mul_assoc] at hmul
  have hm := Nat.mod_add_div n 65536
  omega

/-- The reserve of powers of two pays thirteen bits per full period. -/
def Reserve (k n : Nat) : Prop :=
  ∃ q, 50857*n+64745 = (65536 * 8192^k)*q

private theorem period_of_reserve {k n : Nat} (h : Reserve k n) : Period n := by
  obtain ⟨q,hq⟩ := h
  rw [Nat.mul_assoc] at hq
  have hr := residue_of_multiple hq
  exact Eq.mpr (congrArg Period hr) (residue_period _)

private theorem reserve_step {k n : Nat} (h : Reserve (k+1) n) :
    Reserve k (orbit 13 n) := by
  have p := period_of_reserve h
  obtain ⟨q,hq⟩ := h
  refine ⟨59049*q, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 8192 by decide)
  calc
    8192*(50857*orbit 13 n+64745) = 59049*(50857*n+64745) := by
      have ha := p.affine
      omega
    _ = 8192*((65536*8192^k)*(59049*q)) := by
      rw [hq, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem large_multiple (e lower : Nat) :
    ∃ n q, lower ≤ n ∧ 50857*n+64745 = 2^e*q := by
  induction e with
  | zero => exact ⟨lower,50857*lower+64745,Nat.le_refl _,by simp⟩
  | succ e ih =>
    obtain ⟨n,q,hn,hq⟩ := ih
    by_cases h : q % 2 = 0
    · refine ⟨n,q/2,hn,?_⟩
      rw [hq, Nat.pow_succ, Nat.mul_assoc]
      congr 1
      omega
    · refine ⟨n+2^e,(q+50857)/2,Nat.le_trans hn (Nat.le_add_right n _),?_⟩
      have hlinear : 50857*(n+2^e)+64745 = 2^e*(q+50857) := by
        rw [Nat.mul_add, Nat.add_right_comm, hq, Nat.mul_add, Nat.mul_comm 50857 (2^e)]
      rw [hlinear,Nat.pow_succ,Nat.mul_assoc]
      congr 1
      omega

private theorem initial_reserve (k lower : Nat) : ∃ n, lower ≤ n ∧ Reserve k n := by
  obtain ⟨n,q,hn,hq⟩ := large_multiple (16+13*k) lower
  refine ⟨n,hn,q,?_⟩
  rw [Nat.pow_add, Nat.pow_mul] at hq
  exact hq

private theorem every_period {k n : Nat} (h : Reserve k n) (j : Nat) (hj : j < k) :
    Period (orbit (13*j) n) := by
  induction k generalizing n j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact period_of_reserve h
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm, orbit_add]
      exact ih (reserve_step h) j (by omega)

private theorem all_prefixes_grow {k n : Nat} (h : Reserve k n)
    (j : Nat) (hj : 0 < j) (hb : j ≤ 13*k) : n < orbit j n := by
  induction k generalizing n j with
  | zero => omega
  | succ k ih =>
    have p := period_of_reserve h
    by_cases small : j ≤ 13
    · exact p.growth j hj small
    · have he : j = 13+(j-13) := by omega
      rw [he, orbit_add]
      exact Nat.lt_trans (p.growth 13 (by decide) (by decide))
        (ih (reserve_step h) (j-13) (by omega) (by omega))

/-- For arbitrarily large starting values and arbitrarily many periods,
all recorded blocks occur on the same positive orbit and no noninitial
prefix returns to or below the start. -/
theorem arbitrary_resonance_train (k lower : Nat) :
    ∃ n, lower ≤ n ∧ 0 < n ∧
      (∀ j, j < k → Period (orbit (13*j) n)) ∧
      (∀ j, 0 < j → j ≤ 13*k → n < orbit j n) := by
  obtain ⟨n,hn,h⟩ := initial_reserve k (lower+1)
  exact ⟨n,by omega,by omega,every_period h,all_prefixes_grow h⟩

#print axioms arbitrary_resonance_train
end CollatzResonanceTrain

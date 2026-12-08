/-! Returns to both odd residue classes along positive shortcut Collatz orbits. -/
namespace CollatzOddReturns

def shortcut (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => orbit k (shortcut n)

theorem shortcut_pos {n : Nat} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

theorem orbit_pos (k : Nat) {n : Nat} (hn : 0 < n) : 0 < orbit k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (shortcut_pos hn)

theorem orbit_add (k l n : Nat) : orbit (k+l) n = orbit l (orbit k n) := by
  induction k generalizing n with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (shortcut n)

private theorem find_odd (n : Nat) (hn : 0 < n) :
    ∃ k, orbit k n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 2 = 0
    · have hstep : shortcut n = n/2 := by simp [shortcut,h]
      obtain ⟨k,hk⟩ := ih (shortcut n) (by rw [hstep]; omega) (shortcut_pos hn)
      exact ⟨k+1,hk⟩
    · exact ⟨0, by change n % 2 = 1; omega⟩

private theorem factor_two (m : Nat) (hm : 0 < m) :
    ∃ k q, q % 2 = 1 ∧ m = 2^k * q := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m % 2 = 0
    · obtain ⟨k,q,hq,heq⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨k+1,q,hq,?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc, ← heq]
      omega
    · exact ⟨0,m,by omega,by simp⟩

private theorem odd_to_one_mod_four (k q n : Nat) (hq : q % 2 = 1)
    (hn : n+1 = 2^(k+1) * q) : ∃ j, orbit j n % 4 = 1 := by
  induction k generalizing q n with
  | zero =>
    exact ⟨0, by change n % 4 = 1; change n+1 = 2*q at hn; omega⟩
  | succ k ih =>
    have hdouble : n+1 = 2 * (2^(k+1) * q) := by
      rwa [Nat.pow_succ, Nat.mul_comm (2^(k+1)) 2, Nat.mul_assoc] at hn
    have hfour : n+1 = 4 * (2^k * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc] at hdouble
      omega
    have hnodd : n % 2 ≠ 0 := by omega
    have hstep : shortcut n + 1 = 2^(k+1) * (3*q) := by
      rw [shortcut, ite_eq_right hnodd, ← Nat.mul_assoc, Nat.mul_comm (2^(k+1)) 3, Nat.mul_assoc]
      omega
    obtain ⟨j,hj⟩ := ih (3*q) (shortcut n) (by omega) hstep
    exact ⟨j+1,hj⟩

private theorem odd_eventually_one_mod_four {n : Nat} (hn : n % 2 = 1) :
    ∃ j, orbit j n % 4 = 1 := by
  obtain ⟨k,q,hq,h⟩ := factor_two (n+1) (by omega)
  cases k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h
    omega
  | succ k => exact odd_to_one_mod_four k q n hq h

/-- Every positive start has a future term congruent to one modulo four. -/
theorem reaches_one_mod_four (n : Nat) (hn : 0 < n) :
    ∃ k, orbit k n % 4 = 1 := by
  obtain ⟨k,hk⟩ := find_odd n hn
  obtain ⟨l,hl⟩ := odd_eventually_one_mod_four hk
  exact ⟨k+l, by rwa [orbit_add]⟩

/-- Every positive start reaches one or reaches a term congruent to three modulo four. -/
theorem reaches_one_or_three_mod_four (n : Nat) (hn : 0 < n) :
    ∃ k, orbit k n = 1 ∨ orbit k n % 4 = 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hone : n = 1
    · exact ⟨0, Or.inl hone⟩
    by_cases hthree : n % 4 = 3
    · exact ⟨0, Or.inr hthree⟩
    by_cases heven : n % 2 = 0
    · have hstep : shortcut n = n/2 := by simp [shortcut,heven]
      obtain ⟨k,hk⟩ := ih (shortcut n) (by rw [hstep]; omega) (shortcut_pos hn)
      exact ⟨k+1,hk⟩
    · have hmod : n % 4 = 1 := by omega
      have hstep : shortcut n = (3*n+1)/2 := by simp [shortcut,heven]
      have hstepeven : shortcut n % 2 = 0 := by rw [hstep]; omega
      have hsecond : shortcut (shortcut n) = (3*n+1)/4 := by
        rw [shortcut, ite_eq_left hstepeven, hstep]
        omega
      obtain ⟨k,hk⟩ := ih (shortcut (shortcut n)) (by rw [hsecond]; omega)
        (shortcut_pos (shortcut_pos hn))
      exact ⟨k+1+1,hk⟩

/-- Above every time index of a positive orbit avoiding one, both odd residues
occur. The witnesses have strictly larger indices than the given time. -/
theorem both_odd_classes_infinitely (n : Nat) (hn : 0 < n)
    (avoids : ∀ k, orbit k n ≠ 1) (time : Nat) :
    (∃ i, time < i ∧ orbit i n % 4 = 1) ∧
    (∃ i, time < i ∧ orbit i n % 4 = 3) := by
  let k := time+1
  have hp := orbit_pos k hn
  constructor
  · obtain ⟨l,hl⟩ := reaches_one_mod_four (orbit k n) hp
    exact ⟨k+l, by dsimp [k]; omega, by rwa [orbit_add]⟩
  · obtain ⟨l,hl⟩ := reaches_one_or_three_mod_four (orbit k n) hp
    have hne : orbit l (orbit k n) ≠ 1 := by rw [← orbit_add]; exact avoids _
    exact ⟨k+l, by dsimp [k]; omega, by rw [orbit_add]; exact hl.resolve_left hne⟩

private theorem rank_weak_along (rank : Nat → Nat)
    (weak : ∀ n, 0 < n → rank (shortcut n) ≤ rank n) (k : Nat)
    {n : Nat} (hn : 0 < n) : rank (orbit k n) ≤ rank n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (ih (shortcut_pos hn)) (weak n hn)

/-- A weak natural-valued rank that strictly decreases on either complete
odd residue class would imply that every positive start reaches one. -/
theorem collatz_of_odd_class_rank (rank : Nat → Nat) (residue : Nat)
    (hr : residue = 1 ∨ residue = 3)
    (weak : ∀ n, 0 < n → rank (shortcut n) ≤ rank n)
    (strict : ∀ n, 0 < n → n % 4 = residue → rank (shortcut n) < rank n)
    (n : Nat) (hn : 0 < n) : ∃ k, orbit k n = 1 := by
  classical
  by_cases reaches : ∃ k, orbit k n = 1
  · exact reaches
  · exfalso
    have impossible (v : Nat) : ∀ m, rank m = v → 0 < m → (∀ k, orbit k m ≠ 1) → False := by
      induction v using Nat.strongRecOn with
      | ind v ih =>
        intro m hm hp avoids
        have hboth := both_odd_classes_infinitely m hp avoids 0
        have hd : ∃ j, orbit j m % 4 = residue := by
          rcases hr with rfl | rfl
          · obtain ⟨j,_,hj⟩ := hboth.1
            exact ⟨j,hj⟩
          · obtain ⟨j,_,hj⟩ := hboth.2
            exact ⟨j,hj⟩
        obtain ⟨j,hj⟩ := hd
        let u := shortcut (orbit j m)
        have hdrop : rank u < v :=
          Nat.lt_of_lt_of_le (strict _ (orbit_pos j hp) hj) (hm ▸ rank_weak_along rank weak j hp)
        have hu : 0 < u := shortcut_pos (orbit_pos j hp)
        have htail (l : Nat) : orbit l u ≠ 1 := by
          have h := avoids (j+(l+1))
          rw [orbit_add] at h
          exact h
        exact ih (rank u) hdrop u rfl hu htail
    exact impossible (rank n) n rfl hn (fun k hk => reaches ⟨k,hk⟩)

#print axioms both_odd_classes_infinitely
#print axioms collatz_of_odd_class_rank
end CollatzOddReturns

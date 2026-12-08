import ResonanceSchedules

/-! A finite sequence of growing, fixed-shell checkpoints with both guarded switches. -/
namespace ResonancePeriods
open ResonanceSchedules
open ResonanceSchedules.Block

def period (a : Nat) := copies O (a+4) ++ [B]
def periods (a : Nat) : Nat → List Block
  | 0 => []
  | q+1 => period a ++ periods a q

theorem period_shell {a n m} (h : Path (period a) n m) : V (n+1) (a+6) := by
  obtain ⟨mid,ho,hb⟩ := segment h
  rw [show a+6=2+(a+4) by omega]
  exact (odd_run ho 2).mpr (incoming_B hb)

theorem path_nondecreasing {w n m} (h : Path w n m) : n ≤ m := by
  induction h <;> omega

theorem path_growing {b w n m} (h : Path (b::w) n m) : n < m := by
  cases h with
  | odd x h => have := path_nondecreasing h; omega
  | bridge x h => have := path_nondecreasing h; omega

theorem period_growing {a n m} (h : Path (period a) n m) : n < m :=
  path_growing (b:=O) h

def time : List Block → Nat
  | [] => 0
  | O :: w => time w+1
  | B :: w => time w+3

def orbit : Nat → Nat → Nat
  | 0, n => n
  | j+1, n => orbit j (T n)

/-- At every positive elementary shortcut time along a guarded block path,
the value exceeds its starting integer, including the two interior B steps. -/
theorem first_descent_guard {w n m} (h : Path w n m) :
    orbit (time w) n = m ∧ ∀ j, 0 < j → j ≤ time w → n < orbit j n := by
  induction h with
  | nil => exact ⟨rfl,fun _ hp hle => by change _ ≤ 0 at hle; omega⟩
  | odd x _ ih =>
    refine ⟨?_,?_⟩
    · simpa only [time,orbit,odd_step] using ih.1
    · intro j hp hle
      change j ≤ _ + 1 at hle
      cases j with
      | zero => omega
      | succ j =>
        simp only [orbit,odd_step]
        by_cases he : j = 0
        · subst j; simp only [orbit]; omega
        · have := ih.2 j (by omega) (by omega); omega
  | bridge x _ ih =>
    obtain ⟨h₁,h₂,h₃,gt₁,gt₂,gt₃⟩ := bridge_steps x
    refine ⟨?_,?_⟩
    · simpa only [time,orbit,h₁,h₂,h₃] using ih.1
    · intro j hp hle
      change j ≤ _ + 3 at hle
      by_cases he : j ≤ 3
      · have cases0123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases cases0123 with rfl|rfl|rfl <;> simp only [orbit,h₁,h₂,h₃] <;> omega
      · have htail := ih.2 (j-3) (by omega) (by omega)
        rw [show j = (j-3)+3 by omega]
        simp only [orbit,h₁,h₂,h₃]
        omega

private theorem snoc (b : Block) (n : Nat) : copies b n ++ [b] = copies b (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies,List.cons_append] at *; rw [ih]

/-- At the final odd step the active cost jumps from 3 to 5.
At the bridge the active cost jumps from 5 to a+6. -/
def Switches (a n m : Nat) : Prop :=
  ∃ u v, Path (copies O (a+3)) n u ∧ Path [O] u v ∧ Path [B] v m ∧
    V (u+1) 3 ∧ V (v+5) 5 ∧ V (m+1) (a+6)

theorem switches {a n m last} (p : Path (period a) n m) (q : Path (period a) m last) :
    Switches a n m := by
  have split : period a = copies O (a+3) ++ ([O]++[B]) := by
    unfold period
    rw [← snoc O (a+3), List.append_assoc]
  rw [split] at p
  obtain ⟨u,h₁,hrest⟩ := segment p
  obtain ⟨v,h₂,h₃⟩ := segment hrest
  have htarget := incoming_O3 (w := copies O (a+1) ++ [B]) q
  refine ⟨u,v,h₁,h₂,h₃,?_,?_,period_shell q⟩
  · have hb := incoming_B h₃
    cases h₂ with
    | odd x ht => cases ht; exact (countO x 2).mpr hb
  · cases h₃ with
    | bridge x ht => cases ht; exact (countB x 2).mpr htarget

/-- Extract q+1 exposed checkpoints from a path with one final lookahead period. -/
theorem of_path {a q n last} (h : Path (periods a (q+1)) n last) :
    ∃ g : Nat → Nat, g 0 = n ∧
      (∀ i, i ≤ q → n ≤ g i ∧ V (g i + 1) (a+6)) ∧
      (∀ i, i < q → Path (period a) (g i) (g (i+1)) ∧ g i < g (i+1) ∧
        Switches a (g i) (g (i+1))) := by
  induction q generalizing n with
  | zero =>
    have h' : Path (period a) n last := by simpa [periods] using h
    exact ⟨fun _ => n,rfl,fun _ _ => ⟨Nat.le_refl _,period_shell h'⟩,fun _ hi => by omega⟩
  | succ q ih =>
    obtain ⟨m,hp,ht⟩ := segment h
    obtain ⟨g,hg,hsh,hed⟩ := ih ht
    let g' : Nat → Nat := fun | 0 => n | i+1 => g i
    refine ⟨g',rfl,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨Nat.le_refl _,period_shell hp⟩
      | succ i =>
        obtain ⟨hm,hs⟩ := hsh i (by omega)
        exact ⟨Nat.le_trans (path_nondecreasing hp) hm,hs⟩
    · intro i hi
      cases i with
      | zero =>
        obtain ⟨l,hnext,_⟩ := segment ht
        change Path (period a) n (g 0) ∧ n < g 0 ∧ Switches a n (g 0)
        rw [hg]
        exact ⟨hp,period_growing hp,switches hp hnext⟩
      | succ i => exact hed i (by omega)

theorem checkpoints (q a lower : Nat) : ∃ g : Nat → Nat,
    (∀ i, i ≤ q → lower < g i ∧ V (g i + 1) (a+6)) ∧
    (∀ i, i < q → Path (period a) (g i) (g (i+1)) ∧ g i < g (i+1) ∧
      Switches a (g i) (g (i+1))) := by
  obtain ⟨n,last,hn,h⟩ := realize (periods a (q+1)) lower
  obtain ⟨g,_,hsh,hed⟩ := of_path h
  exact ⟨g,fun i hi => ⟨Nat.lt_of_lt_of_le hn (hsh i hi).1,(hsh i hi).2⟩,hed⟩

/-- Pairwise growth over the inspected checkpoint interval. -/
theorem increasing {g : Nat → Nat} {q : Nat}
    (h : ∀ i, i < q → g i < g (i+1)) {i j : Nat} (hij : i < j) (hj : j ≤ q) :
    g i < g j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last := h j (by omega)
    by_cases he : i = j
    · simpa [he] using last
    · exact Nat.lt_trans (ih (by omega) (by omega)) last

end ResonancePeriods

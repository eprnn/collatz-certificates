import PowerCliqueHW
import CutCells

/-! A coordinatewise monotone map has a common comparison threshold if
every one-variable section is constant or eventually dominates its input.
The threshold can be chosen for the whole map, including all base points. -/

namespace UniformSliceThreshold

abbrev Vec (d : Nat) := Fin d → Nat

def cap {d : Nat} (C : Nat) (x : Vec d) : Vec d := fun i => min (x i) C

def update {d : Nat} (x : Vec d) (i : Fin d) (t : Nat) : Vec d :=
  fun k => if k = i then t else x k

def Mono {d : Nat} (F : Vec d → Vec d) : Prop :=
  ∀ x y, (∀ k, x k ≤ y k) → ∀ j, F x j ≤ F y j

def Constant {d : Nat} (F : Vec d → Vec d) (x : Vec d) (i j : Fin d) : Prop :=
  ∀ t, F (update x i t) j = F (update x i 0) j

def Bound {d : Nat} (F : Vec d → Vec d) (x : Vec d) (i j : Fin d) (C : Nat) : Prop :=
  ∀ t, C ≤ t → t ≤ F (update x i t) j

def SliceDichotomy {d : Nat} (F : Vec d → Vec d) : Prop :=
  ∀ x i j, Constant F x i j ∨ ∃ C, Bound F x i j C

private theorem finiteBound {d : Nat} (f : Vec d) : ∃ M, ∀ i, f i ≤ M := by
  induction d with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨M, hM⟩ := ih (fun i => f i.succ)
    exact ⟨max (f 0) M, fun i => Fin.cases (Nat.le_max_left _ _)
      (fun k => Nat.le_trans (hM k) (Nat.le_max_right _ _)) i⟩

private theorem increasing_index (index : Nat → Nat)
    (strict : ∀ a b, a < b → index a < index b) (n : Nat) : n ≤ index n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := strict n (n + 1) (by omega)
    omega

private theorem update_mono {d : Nat} {x y : Vec d} (xy : ∀ k, x k ≤ y k)
    (i : Fin d) (n : Nat) : ∀ k, update x i n k ≤ update y i n k := by
  intro k
  by_cases e : k = i <;> simp [update, e, xy]

private theorem pair_threshold {d : Nat} (F : Vec d → Vec d)
    (mono : Mono F) (slices : SliceDichotomy F) (i j : Fin d) :
    ∃ C, ∀ x, Constant F x i j ∨ Bound F (cap C x) i j C := by
  apply Classical.byContradiction
  intro none
  have witnesses : ∀ C, ∃ x, ¬ (Constant F x i j ∨ Bound F (cap C x) i j C) := by
    intro C
    apply Classical.byContradiction
    intro miss
    apply none
    exact ⟨C, fun x => Classical.byContradiction (fun h => miss ⟨x, h⟩)⟩
  let seq := fun C => Classical.choose (witnesses C)
  have failure := fun C => Classical.choose_spec (witnesses C)
  obtain ⟨idx, strict, weak⟩ := PowerCliqueHW.dicksonSubseq d seq
  have nconst : ¬ Constant F (seq (idx 0)) i j :=
    fun h => failure (idx 0) (Or.inl h)
  obtain ⟨T, tail⟩ := (slices (seq (idx 0)) i j).resolve_left nconst
  obtain ⟨M, bound⟩ := finiteBound (seq (idx 0))
  let n := max M T
  have large := increasing_index idx strict n
  have Mle : M ≤ idx n := Nat.le_trans (Nat.le_max_left M T) large
  have Tle : T ≤ idx n := Nat.le_trans (Nat.le_max_right M T) large
  have comp : ∀ k, seq (idx 0) k ≤ cap (idx n) (seq (idx n)) k := fun k =>
    Nat.le_min.mpr ⟨weak 0 n (Nat.zero_le n) k, Nat.le_trans (bound k) Mle⟩
  apply failure (idx n)
  right
  intro t ht
  exact Nat.le_trans (tail t (Nat.le_trans Tle ht)) (mono _ _ (update_mono comp i t) j)

/-- One cutoff simultaneously detects all active sections. An active section
at an arbitrary base point is already large on the truncated base point. -/
theorem threshold {d : Nat} (F : Vec d → Vec d) (mono : Mono F)
    (slices : SliceDichotomy F) :
    ∃ C, ∀ x i j, Constant F x i j ∨ Bound F (cap C x) i j C := by
  let cs := fun i j => Classical.choose (pair_threshold F mono slices i j)
  let row := fun i => Classical.choose (finiteBound (cs i))
  have rowBound : ∀ i j, cs i j ≤ row i := fun i => Classical.choose_spec (finiteBound (cs i))
  obtain ⟨C, rows⟩ := finiteBound row
  refine ⟨C, ?_⟩
  intro x i j
  have CSle : cs i j ≤ C := Nat.le_trans (rowBound i j) (rows i)
  have h := Classical.choose_spec (pair_threshold F mono slices i j) x
  rcases h with same | tail
  · exact Or.inl same
  · right
    have comp : ∀ k, cap (cs i j) x k ≤ cap C x k := fun k =>
      Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) CSle⟩
    intro t ht
    exact Nat.le_trans (tail t (Nat.le_trans CSle ht)) (mono _ _ (update_mono comp i t) j)

private def mixed {d : Nat} (x y : Vec d) (k : Nat) : Vec d :=
  fun i => if i.val < k then x i else y i

private theorem rising (f : Nat → Nat) (n : Nat) (h : f 0 < f n) :
    ∃ k, k < n ∧ f k < f (k + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : f n < f (n + 1)
    · exact ⟨n, by omega, last⟩
    · obtain ⟨k, hk, hr⟩ := ih (by omega)
      exact ⟨k, by omega, hr⟩

/-- A strict output drop between two states in the same cell identifies
a strictly dropping input coordinate that bounds this output throughout
that cell. This is the hypothesis of the finite cut-cell pump theorem. -/
theorem exists_drop {d : Nat} (F : Vec d → Vec d) (mono : Mono F)
    (slices : SliceDichotomy F) :
    ∃ C, ∀ x y, cap C x = cap C y → ∀ j, F y j < F x j →
      ∃ i, y i < x i ∧ ∀ z, cap C z = cap C x → z i ≤ F z j := by
  obtain ⟨C, all⟩ := threshold F mono slices
  refine ⟨C, ?_⟩
  intro x y cell j drop
  let m := mixed x y
  have start : m 0 = y := by funext l; simp [m, mixed]
  have finish : m d = x := by funext l; simp only [m, mixed, ite_eq_left l.isLt]
  have climb : F (m 0) j < F (m d) j := by simpa only [start, finish] using drop
  obtain ⟨k, kd, rise⟩ := rising (fun k => F (m k) j) d climb
  let i : Fin d := ⟨k, kd⟩
  have old : update (m k) i (y i) = m k := by
    funext l
    by_cases e : l = i
    · subst l
      simp [update, m, mixed, i]
    · simp [update, e]
  have new : update (m k) i (x i) = m (k + 1) := by
    funext l
    by_cases e : l = i
    · subst l
      simp only [update, m, mixed, i, Nat.lt_succ_self, ite_true]
    · have neval : l.val ≠ k := fun he => e (Fin.ext he)
      have iff' : l.val < k ↔ l.val < k + 1 := by omega
      simp only [update, ite_eq_right e, m, mixed, iff']
  have inc : y i < x i := by
    apply Classical.byContradiction
    intro hn
    have comp : ∀ l, update (m k) i (x i) l ≤ update (m k) i (y i) l := by
      intro l
      by_cases e : l = i
      · simp only [update, ite_eq_left e]; omega
      · simp [update, e]
    have h := mono _ _ comp j
    rw [new, old] at h
    exact Nat.not_lt_of_ge h rise
  have active : ¬ Constant F (m k) i j := by
    intro cn
    have eq := (cn (x i)).trans (cn (y i)).symm
    rw [new, old] at eq
    exact Nat.ne_of_lt rise eq.symm
  have tail := (all (m k) i j).resolve_left active
  have cellMix : cap C (m k) = cap C x := by
    funext l
    by_cases e : l.val < k
    · simp [cap, m, mixed, e]
    · simpa only [cap, m, mixed, ite_eq_right e] using congrFun cell.symm l
  have ci : C ≤ x i := by
    have eq := congrFun cell i
    change min (x i) C = min (y i) C at eq
    omega
  refine ⟨i, inc, ?_⟩
  intro z cz
  have hi : C ≤ z i := by
    have eq := congrFun cz i
    change min (z i) C = min (x i) C at eq
    omega
  have tz := tail (z i) hi
  have comp : ∀ l, update (cap C (m k)) i (z i) l ≤ z l := by
    intro l
    by_cases e : l = i
    · subst l
      simp [update]
    · simp only [update, ite_eq_right e]
      rw [cellMix, ← cz]
      exact Nat.min_le_left _ _
  exact Nat.le_trans tz (mono _ _ comp j)

/-- The uniform stride supplied by the cell theorem is independent of the
starting state. Only the section dichotomy and weak monotonicity are needed. -/
theorem uniform_pump {d : Nat} (F : Vec d → Vec d) (mono : Mono F)
    (slices : SliceDichotomy F) : ∃ K T : Nat, 0 < T ∧ ∀ x i,
      RLPumpBridge.iter F K x i ≤ RLPumpBridge.iter F (K + T) x i := by
  obtain ⟨C, hC⟩ := exists_drop F mono slices
  exact CutCells.uniform_pump (C := C) hC

end UniformSliceThreshold

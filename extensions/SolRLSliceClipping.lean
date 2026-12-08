import PowerCliqueHW

namespace SolRLSliceClipping

open PowerCliqueHW PowerCliqueWQO

/-- Every subset of a WQO has a finite list of members that cover it from below. -/
theorem finiteBasis {α : Type u} (order : WQO α) (P : α → Prop) :
    ∃ basis : List {x // P x},
      ∀ x, P x → ∃ w ∈ basis, order.le w.val x := by
  apply Classical.byContradiction
  intro noBasis
  have uncovered (basis : List {x // P x}) :
      ∃ x : {x // P x}, ∀ w ∈ basis, ¬ order.le w.val x.val := by
    apply Classical.byContradiction
    intro noUncovered
    apply noBasis
    refine ⟨basis, ?_⟩
    intro x hx
    apply Classical.byContradiction
    intro noWitness
    apply noUncovered
    exact ⟨⟨x, hx⟩, fun w hw hle => noWitness ⟨w, hw, hle⟩⟩
  let next := fun basis => Classical.choose (uncovered basis)
  let history : Nat → List {x // P x} :=
    Nat.rec [] (fun _ basis => next basis :: basis)
  let seq := fun n => next (history n)
  have past (i j : Nat) (h : i < j) : seq i ∈ history j := by
    induction j with
    | zero => omega
    | succ j ih =>
      change seq i ∈ seq j :: history j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with hij | hij
      · subst j
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hij)
  obtain ⟨i, j, hij, hle⟩ := order.goodPair (fun n => (seq n).val)
  exact Classical.choose_spec (uncovered (history j)) (seq i) (past i j hij) hle

def replace {d : Nat} (z : Fin d → Nat) (i : Fin d) (n : Nat) : Fin d → Nat :=
  fun k => if k = i then n else z k

def clip {d : Nat} (cap : Nat) (z : Fin d → Nat) : Fin d → Nat :=
  fun k => min (z k) cap

def active {d : Nat} (F : (Fin d → Nat) → Fin d → Nat)
    (i j : Fin d) (z : Fin d → Nat) : Prop :=
  ∃ n, F (replace z i 0) j < F (replace z i n) j

private theorem replace_mono {d : Nat} {z z' : Fin d → Nat} (h : weakLE z z')
    (i : Fin d) (n : Nat) : weakLE (replace z i n) (replace z' i n) := by
  intro k
  by_cases hk : k = i
  · simp [replace, hk]
  · simpa [replace, hk] using h k

private theorem active_mono {d : Nat} (F : (Fin d → Nat) → Fin d → Nat)
    (i j : Fin d)
    (mono : ∀ {a b}, weakLE a b → weakLE (F a) (F b))
    (dominates : ∀ z, active F i j z → ∃ threshold, ∀ n, threshold ≤ n →
      n ≤ F (replace z i n) j)
    {z z' : Fin d → Nat} (hle : weakLE z z') (hz : active F i j z) :
    active F i j z' := by
  obtain ⟨threshold, hthreshold⟩ := dominates z hz
  let n := max threshold (F (replace z' i 0) j + 1)
  have hn : n ≤ F (replace z i n) j :=
    hthreshold n (Nat.le_max_left _ _)
  have hbase : F (replace z' i 0) j + 1 ≤ n := Nat.le_max_right _ _
  have hout := mono (replace_mono hle i n) j
  exact ⟨n, by omega⟩

private theorem le_foldr_max (values : List Nat) {a : Nat} (ha : a ∈ values) :
    a ≤ values.foldr max 0 := by
  induction values with
  | nil => simp at ha
  | cons b values ih =>
    change a ≤ max b (values.foldr max 0)
    rcases List.mem_cons.mp ha with hab | ha
    · subst b
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ha) (Nat.le_max_right _ _)

/-- A finite collection of active witnesses yields one cap bound for this pair
of input and output coordinates. -/
theorem uniformClipping {d : Nat} (F : (Fin d → Nat) → Fin d → Nat)
    (i j : Fin d)
    (mono : ∀ {a b}, weakLE a b → weakLE (F a) (F b))
    (dominates : ∀ z, active F i j z → ∃ threshold, ∀ n, threshold ≤ n →
      n ≤ F (replace z i n) j) :
    ∃ C : Nat, ∀ cap : Nat, C ≤ cap →
      (∀ z, active F i j (clip cap z) ↔ active F i j z) ∧
      (∀ z, active F i j z → ∀ n, cap ≤ n → n ≤ F (replace z i n) j) := by
  obtain ⟨basis, covers⟩ := finiteBasis (vectorWQO d) (active F i j)
  let threshold (w : {z // active F i j z}) := Classical.choose (dominates w.val w.property)
  let entries (w : {z // active F i j z}) : List Nat := threshold w :: List.ofFn w.val
  let values := basis.flatMap entries
  refine ⟨max 1 (values.foldr max 0), ?_⟩
  intro cap hcap
  have bounded (w : {z // active F i j z}) (hw : w ∈ basis)
      (a : Nat) (ha : a ∈ entries w) : a ≤ cap :=
    Nat.le_trans (le_foldr_max values (List.mem_flatMap_of_mem hw ha))
      (Nat.le_trans (Nat.le_max_right _ _) hcap)
  have upward {a b} : weakLE a b → active F i j a → active F i j b :=
    active_mono F i j mono dominates
  constructor
  · intro z
    constructor
    · exact upward (fun k => Nat.min_le_left (z k) cap)
    · intro hz
      obtain ⟨w, hw, hle⟩ := covers z hz
      apply upward (a := w.val) _ w.property
      intro k
      exact Nat.le_min_of_le_of_le (hle k)
        (bounded w hw (w.val k)
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  · intro z hz n hn
    obtain ⟨w, hw, hle⟩ := covers z hz
    have hthreshold : threshold w ≤ cap :=
      bounded w hw _ List.mem_cons_self
    have hwitness : n ≤ F (replace w.val i n) j :=
      Classical.choose_spec (dominates w.val w.property) n (Nat.le_trans hthreshold hn)
    exact Nat.le_trans hwitness (mono (replace_mono hle i n) j)

/-- Divisibility of increments above the initial value supplies a slice threshold. -/
theorem constantOrEventuallyDominatesOfDvd (g : Nat → Nat)
    (mono : ∀ {a b}, a ≤ b → g a ≤ g b)
    (dvd : ∀ n, n ∣ g n - g 0) :
    (∀ n, g n = g 0) ∨ ∃ threshold, ∀ n, threshold ≤ n → n ≤ g n := by
  classical
  by_cases increasing : ∃ n, g 0 < g n
  · obtain ⟨threshold, hthreshold⟩ := increasing
    right
    refine ⟨threshold, fun n hn => ?_⟩
    have positive : 0 < g n - g 0 := by
      have := mono hn
      omega
    exact Nat.le_trans (Nat.le_of_dvd positive (dvd n)) (Nat.sub_le _ _)
  · left
    intro n
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => increasing ⟨n, h⟩))
      (mono (Nat.zero_le n))

end SolRLSliceClipping

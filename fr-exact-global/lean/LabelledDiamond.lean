import Std

/-! A one-step commuting square preserves both residual labels. A path to a normal
form then determines every completed path, including the multiset of its labels.
An incomplete path can be extended to that same normal form. -/
namespace LabelledDiamond

universe u v
variable {α : Type u} {ℓ : Type v}

inductive Path (S : α → ℓ → α → Prop) : α → List ℓ → α → Prop where
  | nil (x : α) : Path S x [] x
  | cons {x y z : α} {l : ℓ} {ls : List ℓ} : S x l y → Path S y ls z → Path S x (l::ls) z

def Normal (S : α → ℓ → α → Prop) (x : α) := ∀ l y, ¬ S x l y

def Diamond (S : α → ℓ → α → Prop) :=
  ∀ {x l y r z}, S x l y → S x r z →
    (l = r ∧ y = z) ∨ ∃ u, S y r u ∧ S z l u

variable {S : α → ℓ → α → Prop}

/-- Move a given enabled step to the beginning of a normalizing path. -/
theorem strip {x y z l ls} (diam : Diamond S) (p : Path S x ls z)
    (endNormal : Normal S z) (step : S x l y) :
    ∃ ms, Path S y ms z ∧ ls.Perm (l::ms) := by
  induction p generalizing y l with
  | nil x => exact (endNormal _ _ step).elim
  | @cons x a z r rs first tail ih =>
    rcases diam step first with ⟨rfl,rfl⟩ | ⟨v,hY,hA⟩
    · exact ⟨_, tail, .refl _⟩
    · obtain ⟨ms, hm, perm⟩ := ih endNormal hA
      exact ⟨r::ms, .cons hY hm, (perm.cons r).trans (.swap _ _ _)⟩

/-- Any competing finite prefix extends to the given normal form. It can use at
most the multiplicity of each label in the full normalizing path. -/
theorem complete {x y z ls ps} (diam : Diamond S) (normalizes : Path S x ls z)
    (endNormal : Normal S z) (pre : Path S x ps y) :
    ∃ tail, Path S y tail z ∧ ls.Perm (ps++tail) := by
  induction pre generalizing ls with
  | nil x => exact ⟨ls,normalizes,.refl _⟩
  | @cons x a y l ps first rest ih =>
    obtain ⟨ms,hm,perm⟩ := strip diam normalizes endNormal first
    obtain ⟨tail,ht,pt⟩ := ih hm
    exact ⟨tail,ht,perm.trans (pt.cons l)⟩

/-- All complete schedules from one source have the same normal form and label multiset. -/
theorem unique {x y z ls ms} (diam : Diamond S) (p : Path S x ls y) (q : Path S x ms z)
    (ny : Normal S y) (nz : Normal S z) : y = z ∧ ls.Perm ms := by
  obtain ⟨tail, htail, hp⟩ := complete diam p ny q
  cases htail with
  | nil => exact ⟨rfl, by simpa using hp⟩
  | cons first _ => exact (nz _ _ first).elim

/-- Exact per-label occurrence counts in any two completed schedules. -/
theorem counts [DecidableEq ℓ] {x y z ls ms} (diam : Diamond S)
    (p : Path S x ls y) (q : Path S x ms z) (ny : Normal S y) (nz : Normal S z) (l : ℓ) :
    ls.count l = ms.count l := (unique diam p q ny nz).2.count_eq l

/-- A single normalizing path already excludes every infinite execution from
its source: projecting an arbitrary first step strictly shortens that path. -/
theorem stronglyNormalizing {x z ls} (diam : Diamond S) (p : Path S x ls z)
    (nz : Normal S z) : Acc (fun y x => ∃ l, S x l y) x := by
  constructor
  intro y next
  obtain ⟨l,first⟩ := next
  obtain ⟨ms,q,perm⟩ := strip diam p nz first
  exact stronglyNormalizing diam q nz
termination_by ls.length
decreasing_by
  have h := perm.length_eq
  simp only [List.length_cons] at h
  omega

end LabelledDiamond

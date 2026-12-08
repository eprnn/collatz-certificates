import ChamberPrep
import CanonicalHorizon

namespace BoundaryLinear
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open DeletedDiamond (Allow)
open CanonicalHorizon (growth growthCount)
open ClockedYAH (cost spent)
open OneSidedCost (bits ters)

/-- Total uses of the three left-boundary and two right-boundary rules. -/
def boundaryCount (rs : List Rule) := growthCount rs + spent rs

def boundaryCost (r : Rule) := growth r + cost r

@[simp] theorem boundary_nil : boundaryCount [] = 0 := rfl

@[simp] theorem boundary_append (rs qs : List Rule) :
    boundaryCount (rs++qs) = boundaryCount rs + boundaryCount qs := by
  simp [boundaryCount]; omega

@[simp] theorem boundary_singleton (q : Rule) : boundaryCount [q] = boundaryCost q := by
  simp [boundaryCount,boundaryCost, growthCount,spent]

@[simp] theorem boundary_cons (q : Rule) (rs : List Rule) :
    boundaryCount (q::rs) = boundaryCost q + boundaryCount rs := by
  change boundaryCount ([q]++rs) = _
  rw [boundary_append,boundary_singleton]

theorem boundary_perm {rs qs : List Rule} (p : rs.Perm qs) : boundaryCount rs = boundaryCount qs := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem left_change {q : Rule} (hq : q ∈ rules) (no : R ∉ q.1) :
    ters q.2 + boundaryCost q = ters q.1 := by
  simp [rules] at hq
  rcases hq with h|h|h|h|h|h|h|h|h|h|h <;> subst q <;>
    first | exact (no (by decide)).elim | decide

private theorem right_change {q : Rule} (hq : q ∈ rules) (no : L ∉ q.1) :
    bits q.2 + boundaryCost q = bits q.1 := by
  simp [rules] at hq
  rcases hq with h|h|h|h|h|h|h|h|h|h|h <;> subst q <;>
    first | exact (no (by decide)).elim | decide

/-- Without right actions every boundary step consumes one preexisting ternary. -/
theorem no_right {rs s t} (p : Traced rs s t) (no : ∀ q ∈ rs, R ∉ q.1) :
    ters t + boundaryCount rs = ters s := by
  induction p with
  | nil => simp
  | @snoc rs x pre post lhs rhs h valid ih =>
    have hb := ih (fun q mem => no q (List.mem_append_left _ mem))
    have hc := left_change valid (no _ (by simp))
    change ters rhs + boundaryCost (lhs,rhs) = ters lhs at hc
    simp only [OneSidedCost.ters_append,boundary_append,boundary_singleton] at hb ⊢
    omega

/-- Without left actions every boundary step consumes one preexisting binary bit. -/
theorem no_left {rs s t} (p : Traced rs s t) (no : ∀ q ∈ rs, L ∉ q.1) :
    bits t + boundaryCount rs = bits s := by
  induction p with
  | nil => simp
  | @snoc rs x pre post lhs rhs h valid ih =>
    have hb := ih (fun q mem => no q (List.mem_append_left _ mem))
    have hc := right_change valid (no _ (by simp))
    change bits rhs + boundaryCost (lhs,rhs) = bits lhs at hc
    simp only [OneSidedCost.bits_append,boundary_append,boundary_singleton] at hb ⊢
    omega

private theorem marker_rule {r : Rule} (hr : r∈rules) (m : Sym) (hm : m=L ∨ m=R) :
    m∈r.2 ↔ m∈r.1 := by
  simp [rules] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> rcases hm with rfl|rfl <;> decide

theorem no_marker {rs s t} (p : Traced rs s t) {m : Sym} (hm : m=L ∨ m=R) (no : m ∉ s) :
    m ∉ t ∧ ∀ q ∈ rs, m ∉ q.1 := by
  induction p with
  | nil => exact ⟨no,by simp⟩
  | @snoc rs x pre post lhs rhs prev valid ih =>
    obtain ⟨absent,good⟩ := ih no
    have hs : m ∉ pre ∧ m ∉ lhs ∧ m ∉ post := by simpa [not_or,and_assoc] using absent
    have hnew : m ∉ rhs := fun hit => hs.2.1 ((marker_rule valid m hm).mp hit)
    refine ⟨by simp [hs.1,hs.2.2,hnew],?_⟩
    intro q hq
    rcases List.mem_append.mp hq with old|last
    · exact good q old
    · obtain rfl := List.mem_singleton.mp last; exact hs.2.1

theorem one_sided {rs s t} (p : Traced rs s t) (side : L ∉ s ∨ R ∉ s) :
    boundaryCount rs ≤ s.length := by
  have h := OneSidedCost.count_le s
  rcases side with hl|hr
  · have := no_left p (no_marker p (.inl rfl) hl).2; omega
  · have := no_right p (no_marker p (.inr rfl) hr).2; omega

theorem wall {allow : Allow} {rs w t} (hw : ChamberPrep.Wall allow w) (p : DeletedDiamond.Path allow w rs t) :
    boundaryCount rs ≤ w.length := by
  obtain ⟨pre,a,b,out,post,found,ban,rfl,hl,hr⟩ := hw
  obtain ⟨x,y,ls,ms,_,left,right,perm⟩ := DeletedDiamond.wall_split found ban pre post p
  have bl := one_sided left.traced.1 (.inr hl)
  have br := one_sided right.traced.1 (.inl hr)
  rw [boundary_perm perm,boundary_append,List.length_append,List.length_cons,List.length_cons]
  omega

/-- A normalizing path with a prescribed boundary cost bounds that cost for
all alternate prefixes, even if they end before reaching the normal form. -/
theorem project {allow : Allow} {rs w n qs v} (h : DeletedDiamond.Path allow w rs n)
    (norm : DeletedDiamond.Normal allow n) (p : DeletedDiamond.Path allow w qs v) :
    boundaryCount qs ≤ boundaryCount rs := by
  obtain ⟨tail,_,perm⟩ := DeletedDiamond.complete h norm p
  rw [boundary_perm perm, boundary_append]; omega

def HasBound (allow : Allow) (w : Word) (budget : Nat) :=
  ∃ rs n, DeletedDiamond.Path allow w rs n ∧ DeletedDiamond.Normal allow n ∧ boundaryCount rs ≤ budget

theorem HasBound.prefix {allow : Allow} {w rs v budget} (pre : DeletedDiamond.Path allow w rs v)
    (h : HasBound allow v budget) : HasBound allow w (boundaryCount rs+budget) := by
  obtain ⟨qs,n,tail,norm,bd⟩ := h
  exact ⟨rs++qs,n,pre.trans tail,norm,by rw [boundary_append]; omega⟩

theorem wall_normal {allow : Allow} {w} (h : ChamberPrep.Wall allow w) : HasBound allow w w.length := by
  obtain ⟨rs,n,p,norm,_⟩ := DeletedDiamond.normalizer (fun path => ChamberPrep.wall_length_bound h path)
  exact ⟨rs,n,p,norm,wall h p⟩

theorem normal_bound {allow : Allow} {w} (norm : DeletedDiamond.Normal allow w) : HasBound allow w 0 :=
  ⟨[],w,.nil _,norm,Nat.zero_le _⟩

theorem HasBound.weaken {allow : Allow} {w n m} (h : HasBound allow w n) (le : n≤m) : HasBound allow w m := by
  obtain ⟨rs,z,path,norm,b⟩ := h
  exact ⟨rs,z,path,norm,Nat.le_trans b le⟩

theorem HasBound.all {allow : Allow} {w n qs t} (h : HasBound allow w n) (p : DeletedDiamond.Path allow w qs t) :
    boundaryCount qs ≤ n := by
  obtain ⟨rs,z,path,norm,b⟩ := h
  exact Nat.le_trans (project path norm p) b

end BoundaryLinear

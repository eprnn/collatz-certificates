import DeletedDiamond
import OneSidedCost

namespace Chambers
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open DeletedDiamond (Allow lookup)
abbrev Step := DeletedDiamond.Step
abbrev Path := DeletedDiamond.Path

private theorem at_ends {a b out} (h : lookup a b=some out) :
    out ≠ [] ∧ a ≠ R ∧ b ≠ L ∧
    (a=L → out.head?=some L) ∧ (b=R → out.getLast?=some R) ∧
    (L ∈ out ↔ L ∈ [a,b]) ∧ (R ∈ out ↔ R ∈ [a,b]) := by
  cases a <;> cases b <;> simp only [lookup,Option.some.injEq] at h <;>
    first | contradiction | subst out; decide

variable {allow : Allow}

private theorem as_context {s r t} (h : Step allow s r t) :
    ∃ (p : Word) (a b : Sym) (out q : Word), s=p++[a,b]++q ∧ t=p++out++q ∧
      lookup a b=some out ∧ r=([a,b],out) := by
  induction h with
  | here hl _ => exact ⟨[],_,_,_,_,rfl,rfl,hl,rfl⟩
  | there a h ih =>
    obtain ⟨p,x,y,o,q,rfl,rfl,hl,rfl⟩ := ih
    exact ⟨a::p,x,y,o,q,rfl,rfl,hl,rfl⟩

private theorem keep_left {s r t} (h : Step allow s r t) (head : s.head?=some L) :
    t.head?=some L := by
  obtain ⟨p,a,b,out,q,rfl,rfl,hl,rfl⟩ := as_context h
  cases p with
  | cons _ _ => exact head
  | nil =>
    have he : a=L := Option.some.inj head
    have ho := (at_ends hl).2.2.2.1 he
    simp [ho]

private theorem keep_right {s r t} (h : Step allow s r t) (last : s.getLast?=some R) :
    t.getLast?=some R := by
  obtain ⟨p,a,b,out,q,rfl,rfl,hl,rfl⟩ := as_context h
  cases hq : q.getLast? with
  | some d => simpa [List.getLast?_append,List.getLast?_cons,hq] using last
  | none =>
    have eq : b=R := by simpa [List.getLast?_append,List.getLast?_cons,hq] using last
    have ho := (at_ends hl).2.2.2.2.1 eq
    simp [List.getLast?_append,hq,ho]

private theorem keep_marker {s r t m} (hm : m=L ∨ m=R) (h : Step allow s r t) (no : m ∉ s) :
    m ∉ r.1 ∧ m ∉ t := by
  obtain ⟨p,a,b,out,q,rfl,rfl,hl,rfl⟩ := as_context h
  have pqr : m ∉ p ∧ m ∉ [a,b] ∧ m ∉ q := by simpa [not_or,and_assoc] using no
  have hout : m ∉ out := by
    rcases hm with rfl|rfl
    · exact fun g => pqr.2.1 ((at_ends hl).2.2.2.2.2.1.mp g)
    · exact fun g => pqr.2.1 ((at_ends hl).2.2.2.2.2.2.mp g)
  exact ⟨pqr.2.1,by simp [pqr.1,hout,pqr.2.2]⟩

private theorem path_marker {s rs t m} (hm : m=L ∨ m=R) (h : Path allow s rs t) (no : m ∉ s) :
    ∀ q ∈ rs, m ∉ q.1 := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    obtain ⟨hr,ht⟩ := keep_marker hm step no
    simpa using And.intro hr (ih ht)

theorem one_sided {s rs t} (h : Path allow s rs t) (side : L ∉ s ∨ R ∉ s) :
    rs.length ≤ s.length * (s.length+1) := by
  apply OneSidedCost.one_sided (DeletedDiamond.Path.traced h).1
  rcases side with hl|hr
  · exact .inl (path_marker (.inl rfl) h hl)
  · exact .inr (path_marker (.inr rfl) h hr)

/-- A cut before a left marker or after a right marker remains uncrossable. -/
def Cut (p q : Word) := q.head?=some L ∨ p.getLast?=some R

private theorem split_step (p q : Word) (cut : Cut p q) {r t}
    (h : Step allow (p++q) r t) :
    (∃ p', Step allow p r p' ∧ t=p'++q) ∨ (∃ q', Step allow q r q' ∧ t=p++q') := by
  induction p generalizing t with
  | nil => exact .inr ⟨t,h,rfl⟩
  | cons c p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact .inl ⟨t,h,by simp⟩
      | cons d q =>
        cases h with
        | here hr _ =>
          exact (cut.elim (fun h => (at_ends hr).2.2.1 (Option.some.inj h))
            (fun h => (at_ends hr).2.1 (Option.some.inj h))).elim
        | there _ g => exact .inr ⟨_,g,rfl⟩
    | cons d p =>
      have cut' : Cut (d::p) q := by simpa [Cut] using cut
      cases h with
      | @here _ _ out _ hr ok =>
        exact .inl ⟨out++p,.here hr ok,by simp [List.append_assoc]⟩
      | there _ g =>
        rcases ih cut' g with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
        · exact .inl ⟨c::v,.there c hv,rfl⟩
        · exact .inr ⟨v,hv,rfl⟩

theorem split_path (p q : Word) (cut : Cut p q) {rs t} (h : Path allow (p++q) rs t) :
    ∃ x y ls ms, t=x++y ∧ Path allow p ls x ∧ Path allow q ms y ∧ rs.Perm (ls++ms) := by
  induction rs generalizing p q with
  | nil => cases h; exact ⟨_,_,[],[],rfl,.nil _,.nil _,.refl _⟩
  | cons r rs ih =>
    cases h with
    | cons step tail =>
      rcases split_step p q cut step with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
      · have newCut : Cut v q := cut.imp id (keep_right hv)
        obtain ⟨x,y,ls,ms,he,hl,hm,perm⟩ := ih _ _ newCut tail
        exact ⟨x,y,r::ls,ms,he,.cons hv hl,hm,perm.cons r⟩
      · have newCut : Cut p v := cut.imp (keep_left hv) id
        obtain ⟨x,y,ls,ms,he,hl,hm,perm⟩ := ih _ _ newCut tail
        exact ⟨x,y,ls,r::ms,he,hl,.cons hv hm,(perm.cons r).trans List.perm_middle.symm⟩

/-- A payload between adjacent delimiters contains only binary and ternary digits. -/
def Digits (w : Word) := L ∉ w ∧ R ∉ w

def Splits (w : Word) := ∃ p q : Word, p ≠ [] ∧ q ≠ [] ∧ w=p++q ∧ Cut p q

theorem classify (w : Word) : (L ∉ w ∨ R ∉ w) ∨ (∃ d, Digits d ∧ w=L::d++[R]) ∨ Splits w := by
  by_cases split : Splits w
  · exact .inr (.inr split)
  by_cases hl : L ∈ w
  case neg => exact .inl (.inl hl)
  by_cases hr : R ∈ w
  case neg => exact .inl (.inr hr)
  have front (u v : Word) (eq : w=u++L::v) : u=[] := by
    by_cases h : u=[]
    · exact h
    · exact (split ⟨u,L::v,h,by simp,eq,.inl rfl⟩).elim
  have back (u v : Word) (eq : w=u++R::v) : v=[] := by
    by_cases h : v=[]
    · exact h
    · exact (split ⟨u++[R],v,by simp,h,by simpa [List.append_assoc] using eq,.inr (by simp)⟩).elim
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp hl
  obtain rfl := front u v eq
  change w=L::v at eq
  obtain ⟨d,tail,eq'⟩ := List.mem_iff_append.mp (show R∈v by simpa [eq] using hr)
  have et := back (L::d) tail (by simp [eq,eq'])
  subst tail
  have whole : w=L::d++[R] := by simp [eq,eq']
  refine .inr (.inl ⟨d,⟨?_,?_⟩,whole⟩)
  · intro hm
    obtain ⟨a,b,hd⟩ := List.mem_iff_append.mp hm
    have bad := front (L::a) (b++[R]) (by simp [whole,hd,List.append_assoc])
    contradiction
  · intro hm
    obtain ⟨a,b,hd⟩ := List.mem_iff_append.mp hm
    have bad := back (L::a) (b++[R]) (by simp [whole,hd,List.append_assoc])
    simp at bad

/-- Transfer a proper-chamber estimate to every word. `combine` expresses
superadditivity in input length. Endpoints of the paths are unrestricted. -/
theorem all_words (B : Nat → Nat) (side : ∀ n, n*(n+1) ≤ B n)
    (combine : ∀ n m, B n + B m ≤ B (n+m))
    (bracket : ∀ d, Digits d → ∀ {rs t}, Path allow (L::d++[R]) rs t →
        rs.length ≤ B (L::d++[R]).length)
    (w : Word) {rs t} (h : Path allow w rs t) : rs.length ≤ B w.length := by
  rcases classify w with hs | ⟨d,hd,rfl⟩ | ⟨p,q,hp,hq,rfl,hc⟩
  · exact Nat.le_trans (one_sided h hs) (side _)
  · exact bracket d hd h
  · obtain ⟨x,y,ls,ms,_,hl,hm,perm⟩ := split_path p q hc h
    have bl := all_words B side combine bracket p hl
    have br := all_words B side combine bracket q hm
    rw [perm.length_eq, List.length_append, List.length_append]
    exact Nat.le_trans (Nat.add_le_add bl br) (combine _ _)
termination_by w.length
decreasing_by
  all_goals
    have e : w = p++q := by assumption
    rw [e,List.length_append]
    have hp' := List.length_pos_iff.mpr hp
    have hq' := List.length_pos_iff.mpr hq
    omega

/-- A single uniform quadratic estimate on complete chambers suffices for the
same constant on arbitrary inputs over the seven-symbol alphabet. -/
theorem quadratic (C : Nat) (hC : 1 ≤ C)
    (bracket : ∀ d, Digits d → ∀ {rs t}, Path allow (L::d++[R]) rs t →
        rs.length ≤ C * ((L::d++[R]).length * ((L::d++[R]).length+1)))
    {w rs t} (h : Path allow w rs t) : rs.length ≤ C * (w.length * (w.length+1)) := by
  apply all_words (fun n => C*(n*(n+1))) _ _ bracket w h
  · intro n
    exact Nat.le_mul_of_pos_left _ hC
  · intro n m
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    simp only [Nat.add_mul,Nat.mul_add]
    omega

/-- The reduction stated directly for literal YAH derivations and an arbitrary
set of permitted labels. -/
theorem quadratic_traced (C : Nat) (hC : 1 ≤ C)
    (bracket : ∀ d, Digits d → ∀ {rs t}, Traced rs (L::d++[R]) t → (∀ r ∈ rs, allow r) →
        rs.length ≤ C * ((L::d++[R]).length * ((L::d++[R]).length+1)))
    {w rs t} (h : Traced rs w t) (permitted : ∀ r ∈ rs, allow r) :
    rs.length ≤ C * (w.length * (w.length+1)) := by
  apply quadratic C hC _ (DeletedDiamond.of_traced h permitted)
  intro d hd rs t p
  exact bracket d hd (DeletedDiamond.Path.traced p).1 (DeletedDiamond.Path.traced p).2

end Chambers

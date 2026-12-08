import LabelledDiamond
import PowerCliqueCoverage

namespace DeletedDiamond
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage

abbrev Allow := Rule → Prop

/-- An executable lookup of the eleven ordinary rules. `lookup_rules` and
`rules_lookup` check both directions against the original literal table. -/
def lookup : Sym → Sym → Option Word
  | .f,.R => some [.R]
  | .t,.R => some [.d2,.R]
  | .f,.d0 => some [.d0,.f]
  | .f,.d1 => some [.d0,.t]
  | .f,.d2 => some [.d1,.f]
  | .t,.d0 => some [.d1,.t]
  | .t,.d1 => some [.d2,.f]
  | .t,.d2 => some [.d2,.t]
  | .L,.d0 => some [.L,.t]
  | .L,.d1 => some [.L,.f,.f]
  | .L,.d2 => some [.L,.f,.t]
  | _,_ => none

theorem lookup_rules {a b out} (h : lookup a b = some out) : ([a,b],out) ∈ rules := by
  cases a <;> cases b <;> simp only [lookup,Option.some.injEq] at h <;>
    first | contradiction | subst out; decide

theorem rules_lookup {r : Rule} (h : r ∈ rules) : ∃ a b, r.1=[a,b] ∧ lookup a b=some r.2 := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl,rfl⟩

private def begins : Sym → Bool
  | .f | .t | .L => true
  | _ => false

private theorem sides {a b out} (h : lookup a b=some out) : begins a=true ∧ begins b=false := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

private theorem no_overlap {a b c u v} (h : lookup a b=some u) (g : lookup b c=some v) : False := by
  have p := (sides h).2
  have q := (sides g).1
  rw [p] at q
  contradiction

inductive Step (allow : Allow) : Word → Rule → Word → Prop where
  | here {a b out : _} {s : Word} : lookup a b = some out → allow ([a,b],out) →
      Step allow (a::b::s) ([a,b],out) (out++s)
  | there {s r t} (a : Sym) : Step allow s r t → Step allow (a::s) r (a::t)

abbrev Path (allow : Allow) := LabelledDiamond.Path (Step allow)
abbrev Normal (allow : Allow) := LabelledDiamond.Normal (Step allow)

variable {allow : Allow}

theorem Step.prefix {s r t} (h : Step allow s r t) (p : Word) : Step allow (p++s) r (p++t) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact Step.there a ih

theorem Step.suffix {s r t} (h : Step allow s r t) (u : Word) : Step allow (s++u) r (t++u) := by
  induction h with
  | @here a b out s rule ok => simpa [List.append_assoc] using (Step.here (s := s++u) rule ok)
  | there a h ih => exact Step.there a ih

private theorem skip_neighbour {a b out s r t} (h : lookup a b=some out)
    (g : Step allow (b::s) r t) : ∃ v, Step allow s r v ∧ t=b::v := by
  cases g with
  | here g _ => exact (no_overlap h g).elim
  | there _ g => exact ⟨_,g,rfl⟩

/-- The same label-preserving diamond holds after deletion of any rules. -/
theorem diamond (allow : Allow) : LabelledDiamond.Diamond (Step allow) := by
  intro x l y r z h g
  induction h generalizing r z with
  | @here a b out s rule ok =>
    cases g with
    | here h' _ =>
      rw [rule] at h'
      cases h'
      exact .inl ⟨rfl,rfl⟩
    | there _ gr =>
      obtain ⟨v,hv,rfl⟩ := skip_neighbour rule gr
      exact .inr ⟨out++v, hv.prefix out, Step.here rule ok⟩
  | @there s l t a old ih =>
    cases g with
    | here gr ok =>
      obtain ⟨v,hv,rfl⟩ := skip_neighbour gr old
      exact .inr ⟨_, Step.here gr ok, hv.prefix _⟩
    | there _ gr =>
      rcases ih gr with ⟨rfl,rfl⟩ | ⟨v,hv,hv'⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨a::v, .there a hv, .there a hv'⟩

theorem Step.traced {x r y} (h : Step allow x r y) : Traced [r] x y ∧ allow r := by
  induction h with
  | @here a b out s hr ok => exact ⟨Traced.snoc [] s (.nil _) (lookup_rules hr),ok⟩
  | there a _ ih => exact ⟨by simpa using ih.1.inContext [a] [],ih.2⟩

theorem Path.traced {x rs y} (h : Path allow x rs y) : Traced rs x y ∧ ∀ r ∈ rs, allow r := by
  induction h with
  | nil x => exact ⟨.nil _,by simp⟩
  | cons first tail ih =>
    obtain ⟨step,ok⟩ := first.traced
    exact ⟨step.trans ih.1, by simpa using And.intro ok ih.2⟩

theorem Path.snoc {x rs y z r} (p : Path allow x rs y) (step : Step allow y r z) : Path allow x (rs++[r]) z := by
  induction p with
  | nil => exact .cons step (.nil _)
  | cons s p ih => exact .cons s (ih step)

theorem of_traced {x rs y} (h : Traced rs x y) (ok : ∀ r ∈ rs, allow r) : Path allow x rs y := by
  induction h with
  | nil => exact .nil _
  | @snoc rs x pre post lhs rhs h rule ih =>
    have hp := ih (fun r hr => ok r (List.mem_append_left _ hr))
    obtain ⟨a,b,eq,hlookup⟩ := rules_lookup rule
    change lhs=[a,b] at eq
    subst lhs
    have hl := ok ([a,b],rhs) (by simp)
    exact hp.snoc (by simpa [List.append_assoc] using (Step.here (s := post) hlookup hl).prefix pre)

theorem path_iff {x rs y} : Path allow x rs y ↔ Traced rs x y ∧ ∀ r ∈ rs, allow r :=
  ⟨Path.traced,fun h => of_traced h.1 h.2⟩

/-- A single normalizing derivation bounds every full or unfinished allowed schedule. -/
theorem complete {x y z rs ps} (p : Path allow x rs z) (nz : Normal allow z)
    (q : Path allow x ps y) : ∃ tail, Path allow y tail z ∧ rs.Perm (ps++tail) :=
  LabelledDiamond.complete (diamond _) p nz q

theorem prefix_length {x y z rs ps} (p : Path allow x rs z) (nz : Normal allow z)
    (q : Path allow x ps y) : ps.length ≤ rs.length := by
  obtain ⟨tail,_,hp⟩ := complete p nz q
  rw [hp.length_eq,List.length_append]; omega

/-- A forbidden redex is a permanent separator. Neither of its symbols can enter
another redex, since no symbol can both begin and end a redex. -/
theorem wall_step {a b out} (hr : lookup a b = some out) (ban : ¬ allow ([a,b],out))
    (pre post : Word) {r t} (h : Step allow (pre ++ a::b::post) r t) :
    (∃ pre', Step allow pre r pre' ∧ t=pre' ++ a::b::post) ∨
    (∃ post', Step allow post r post' ∧ t=pre ++ a::b::post') := by
  induction pre generalizing t with
  | nil =>
    cases h with
    | here h' ok => rw [hr] at h'; cases h'; exact (ban ok).elim
    | there _ g =>
      obtain ⟨v,hv,rfl⟩ := skip_neighbour hr g
      exact .inr ⟨v,hv,rfl⟩
  | cons c pre ih =>
    cases pre with
    | nil =>
      cases h with
      | here h' _ => exact (no_overlap h' hr).elim
      | there _ g =>
        rcases ih g with ⟨v,hv,_⟩ | ⟨v,hv,rfl⟩
        · cases hv
        · exact .inr ⟨v,hv,rfl⟩
    | cons d pre =>
      cases h with
      | @here _ _ s _ h' ok =>
        exact .inl ⟨s++pre,.here h' ok,by simp [List.append_assoc]⟩
      | there _ g =>
        rcases ih g with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
        · exact .inl ⟨c::v,.there c hv,rfl⟩
        · exact .inr ⟨v,hv,rfl⟩

/-- Every path from a word containing a forbidden pair is an interleaving of
paths on its two sides, and preserves that particular pair throughout. -/
theorem wall_split {a b out} (hr : lookup a b=some out) (ban : ¬ allow ([a,b],out))
    (pre post : Word) {rs t} (p : Path allow (pre ++ a::b::post) rs t) :
    ∃ x y ls ms, t=x ++ a::b::y ∧ Path allow pre ls x ∧ Path allow post ms y ∧ rs.Perm (ls++ms) := by
  induction rs generalizing pre post with
  | nil => cases p; exact ⟨_,_,[],[],rfl,.nil _,.nil _,.refl _⟩
  | cons r rs ih =>
    cases p with
    | cons step tail =>
      rcases wall_step hr ban _ _ step with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
      · obtain ⟨x,y,ls,ms,he,hl,hm,perm⟩ := ih _ _ tail
        exact ⟨x,y,r::ls,ms,he,.cons hz hl,hm,perm.cons r⟩
      · obtain ⟨x,y,ls,ms,he,hl,hm,perm⟩ := ih _ _ tail
        exact ⟨x,y,ls,r::ms,he,hl,.cons hz hm,(perm.cons r).trans List.perm_middle.symm⟩

theorem wall_normal {a b out} (hr : lookup a b=some out) (ban : ¬ allow ([a,b],out))
    {pre post : Word} (left : Normal allow pre) (right : Normal allow post) :
    Normal allow (pre ++ a::b::post) := by
  intro r t h
  rcases wall_step hr ban _ _ h with ⟨_,hl,_⟩ | ⟨_,hr,_⟩
  · exact left _ _ hl
  · exact right _ _ hr

theorem Path.prefix {s ls t} (p : Path allow s ls t) (u : Word) : Path allow (u++s) ls (u++t) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.prefix u) ih

theorem Path.suffix {s ls t} (p : Path allow s ls t) (u : Word) : Path allow (s++u) ls (t++u) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.suffix u) ih

theorem Path.trans {x ls y ms z} (p : Path allow x ls y) (q : Path allow y ms z) : Path allow x (ls++ms) z := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

/-- Two component paths can be realized one after the other around any separator. -/
theorem wall_combine {pre x post y ls ms} (left : Path allow pre ls x)
    (right : Path allow post ms y) (a b : Sym) :
    Path allow (pre ++ a::b::post) (ls++ms) (x ++ a::b::y) := by
  have p := left.suffix (a::b::post)
  have q := right.prefix (x++[a,b])
  exact p.trans (by simpa [List.append_assoc] using q)

/-- Uniform per-side finite bounds add, even for an incomplete interleaving. -/
theorem wall_bound {a b out} (hr : lookup a b=some out) (ban : ¬ allow ([a,b],out))
    {pre post : Word} {m n : Nat}
    (left : ∀ {ls x}, Path allow pre ls x → ls.length ≤ m)
    (right : ∀ {ms y}, Path allow post ms y → ms.length ≤ n)
    {rs t} (p : Path allow (pre ++ a::b::post) rs t) : rs.length ≤ m+n := by
  obtain ⟨_,_,_,_,_,hl,hm,perm⟩ := wall_split hr ban _ _ p
  rw [perm.length_eq,List.length_append]
  exact Nat.add_le_add (left hl) (right hm)

/-- A finite uniform bound provides one normalizing path. No restriction on
branching is required. -/
theorem normalizer {x : Word} {m : Nat}
    (bound : ∀ {rs y}, Path allow x rs y → rs.length ≤ m) :
    ∃ rs y, Path allow x rs y ∧ Normal allow y ∧ rs.length ≤ m := by
  induction m generalizing x with
  | zero =>
    refine ⟨[],x,.nil _,?_,by decide⟩
    intro r y h
    have hb := bound (LabelledDiamond.Path.cons h (.nil _))
    change 1 ≤ 0 at hb
    omega
  | succ m ih =>
    by_cases hn : Normal allow x
    · exact ⟨[],x,.nil _,hn,Nat.zero_le _⟩
    · have hstep : ∃ r y, Step allow x r y := by
        apply Classical.byContradiction
        intro h
        exact hn (fun r y hy => h ⟨r,y,hy⟩)
      obtain ⟨r,y,hy⟩ := hstep
      have nextBound {rs z} (q : Path allow y rs z) : rs.length ≤ m := by
        have hb := bound (.cons hy q)
        simpa using hb
      obtain ⟨rs,z,q,nz,len⟩ := ih nextBound
      exact ⟨r::rs,z,.cons hy q,nz, Nat.succ_le_succ len⟩

/-- Follow one convenient allowed prefix. An upper bound for every continuation
at its endpoint transfers to arbitrary schedules at the original source. -/
theorem transport_bound {x rs y} (chosen : Path allow x rs y) {m : Nat}
    (after : ∀ {ls z}, Path allow y ls z → ls.length ≤ m)
    {qs v} (other : Path allow x qs v) : qs.length ≤ rs.length + m := by
  obtain ⟨tail,z,q,nz,bound⟩ := normalizer after
  have h := prefix_length (chosen.trans q) nz other
  rw [List.length_append] at h
  omega

end DeletedDiamond

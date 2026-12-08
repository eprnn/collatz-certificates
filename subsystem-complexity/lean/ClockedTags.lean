import ClockedYAH

namespace ClockedYAH
open PowerCliqueWQO PowerCliqueCoverage

/-- Both right-boundary rules consume one unit at the marker they use. -/
def cost (r : Rule) : Nat := if Sym.R ∈ r.1 then 1 else 0

def spent (rs : List Rule) := (rs.map cost).sum

def Tok.ticks : Tok → Nat
  | .right k => k
  | _ => 0

def ticks (w : TWord) := (w.map Tok.ticks).sum

def Enough (k : Nat) (w : TWord) := ∀ j, Tok.right j ∈ w → k ≤ j

private theorem enough_lower {k m w} (h : Enough k w) (hm : m ≤ k) : Enough m w :=
  fun j hj => Nat.le_trans hm (h j hj)

private theorem variants {r : Rule} (h : r ∈ rules) :
    (∃ b, r = rightRule b) ∨ (∃ b c, r = internalRule b c) ∨ (∃ c, r = boundaryRule c) := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨false,rfl⟩
  · exact .inl ⟨true,rfl⟩
  · exact .inr (.inl ⟨false,.zero,rfl⟩)
  · exact .inr (.inl ⟨false,.one,rfl⟩)
  · exact .inr (.inl ⟨false,.two,rfl⟩)
  · exact .inr (.inl ⟨true,.zero,rfl⟩)
  · exact .inr (.inl ⟨true,.one,rfl⟩)
  · exact .inr (.inl ⟨true,.two,rfl⟩)
  · exact .inr (.inr ⟨.zero,rfl⟩)
  · exact .inr (.inr ⟨.one,rfl⟩)
  · exact .inr (.inr ⟨.two,rfl⟩)

private theorem binary_inv {a : Tok} {b : Bool} (h : a.erase = PowerCliqueWQO.bit b) : a = .bit b := by
  cases a with
  | bit d => cases b <;> cases d <;> first | rfl | contradiction
  | tern j c => cases b <;> cases c <;> contradiction
  | left => cases b <;> contradiction
  | right k => cases b <;> contradiction

private theorem tern_inv {a : Tok} {c : Carry} (h : a.erase = c.sym) : ∃ j, a = .tern j c := by
  cases a with
  | bit b => cases b <;> cases c <;> contradiction
  | tern j d => cases c <;> cases d <;> first | exact ⟨j,rfl⟩ | contradiction
  | left => cases c <;> contradiction
  | right k => cases c <;> contradiction

private theorem left_inv {a : Tok} (h : a.erase = .L) : a = .left := by
  cases a with
  | bit b => cases b <;> contradiction
  | tern j c => cases c <;> contradiction
  | left => rfl
  | right k => contradiction

private theorem right_inv {a : Tok} (h : a.erase = .R) : ∃ k, a = .right k := by
  cases a with
  | bit b => cases b <;> contradiction
  | tern j c => cases c <;> contradiction
  | left => contradiction
  | right k => exact ⟨k,rfl⟩

private theorem pair_inv {w : TWord} {x y : Sym} (he : erase w = [x,y]) :
    ∃ a b, w=[a,b] ∧ a.erase=x ∧ b.erase=y := by
  obtain ⟨a,ws,rfl,ha,hs⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨b,rest,rfl,hb,hr⟩ := List.map_eq_cons_iff.mp hs
  obtain rfl := List.eq_nil_of_map_eq_nil hr
  exact ⟨a,b,rfl,ha,hb⟩

private theorem lift_pair {r : Rule} (hm : r ∈ rules) {w : TWord}
    (he : erase w = r.1) (budget : Enough (cost r) w) :
    ∃ a b l out, w=[a,b] ∧ RuleAt a b l out ∧ l.rule=r := by
  rcases variants hm with ⟨b,rfl⟩ | ⟨b,c,rfl⟩ | ⟨c,rfl⟩
  · obtain ⟨a,t,rfl,ha,ht⟩ := pair_inv he
    obtain rfl := binary_inv ha
    obtain ⟨k,rfl⟩ := right_inv ht
    have hk : 1 ≤ k := by simpa [cost,rightRule] using budget k (by simp)
    cases k with
    | zero => omega
    | succ k =>
      cases b with
      | false => exact ⟨_,_,_,_,rfl,.even k,rfl⟩
      | true => exact ⟨_,_,_,_,rfl,.odd k,rfl⟩
  · obtain ⟨a,t,rfl,ha,ht⟩ := pair_inv he
    obtain rfl := binary_inv ha
    obtain ⟨j,rfl⟩ := tern_inv ht
    exact ⟨_,_,_,_,rfl,.middle b j c,rfl⟩
  · obtain ⟨a,t,rfl,ha,ht⟩ := pair_inv he
    obtain rfl := left_inv ha
    obtain ⟨j,rfl⟩ := tern_inv ht
    exact ⟨_,_,_,_,rfl,.boundary j c,rfl⟩

@[simp] theorem erase_append (a b : TWord) : erase (a++b) = erase a ++ erase b := List.map_append

@[simp] theorem ticks_append (a b : TWord) : ticks (a++b) = ticks a + ticks b := by
  simp [ticks]

@[simp] theorem spent_append (a b : List Rule) : spent (a++b) = spent a + spent b := by
  simp [spent]

private theorem rule_data {a b l out} (h : RuleAt a b l out) :
    erase [a,b]=l.rule.1 ∧ erase out=l.rule.2 ∧ ticks out + cost l.rule = ticks [a,b] := by
  cases h with
  | middle b j c => cases b <;> cases c <;> exact ⟨rfl,rfl,rfl⟩
  | boundary j c => cases c <;> exact ⟨rfl,rfl,rfl⟩
  | even k => exact ⟨rfl,rfl,by simp [ticks,Tok.ticks,cost,rightRule]⟩
  | odd k => exact ⟨rfl,rfl,by simp [ticks,Tok.ticks,cost,rightRule]⟩

private theorem enough_out {a b l out} (h : RuleAt a b l out) (k : Nat)
    (hb : Enough (k + cost l.rule) [a,b]) : Enough k out := by
  intro j hj
  cases h with
  | middle b i c => simp at hj
  | boundary i c => cases c <;> simp [Carry.head] at hj
  | even i =>
    have hp : k+1 ≤ i+1 := hb _ (by simp)
    simp at hj; omega
  | odd i =>
    have hp : k+1 ≤ i+1 := hb _ (by simp)
    simp at hj; omega

private theorem lift_one {r : Rule} (hm : r ∈ rules) (pre post : Word) (w : TWord)
    (he : erase w = pre ++ r.1 ++ post) (k : Nat) (hb : Enough (k + cost r) w) :
    ∃ v l, Step w l v ∧ l.rule = r ∧ erase v = pre ++ r.2 ++ post ∧ Enough k v ∧
      ticks v + cost r = ticks w := by
  obtain ⟨uv,qs,rfl,huv,hq⟩ := List.map_eq_append_iff.mp he
  obtain ⟨us,vs,rfl,hu,hv⟩ := List.map_eq_append_iff.mp huv
  have hmid : Enough (k + cost r) vs := fun j hj => hb j (by simp [hj])
  obtain ⟨a,b,l,out,rfl,hr,rfl⟩ := lift_pair hm hv (enough_lower hmid (by omega))
  obtain ⟨_,ho,hc⟩ := rule_data hr
  have hstep := (Step.here (s := qs) hr).prefix us
  refine ⟨us++out++qs,l, by simpa [List.append_assoc] using hstep, rfl, ?_, ?_, ?_⟩
  · simp only [erase_append,ho]; rw [show erase us=pre from hu,show erase qs=post from hq]
  · intro j hj
    simp only [List.mem_append] at hj
    rcases hj with (h|h)|h
    · exact enough_lower hb (by omega) j (by simp [h])
    · exact enough_out hr k hmid j h
    · exact enough_lower hb (by omega) j (by simp [h])
  · simp only [ticks_append]; omega

private theorem Path.snoc {x ls y z l} (p : Path x ls y) (step : Step y l z) : Path x (ls++[l]) z := by
  induction p with
  | nil => exact .cons step (.nil _)
  | cons s p ih => exact .cons s (ih step)

/-- Lift any finite ordinary trace using any initial decoration carrying enough
fuel at each right marker. The exact total number of consumed ticks is retained. -/
theorem lift_traced {rs x y} (p : Traced rs x y) (w : TWord) (he : erase w=x)
    (k : Nat) (hb : Enough (k + spent rs) w) :
    ∃ v ls, Path w ls v ∧ erase v=y ∧ ls.map Label.rule=rs ∧ Enough k v ∧
      ticks v + spent rs = ticks w := by
  induction p generalizing k with
  | nil => exact ⟨w,[],.nil _,he,rfl,hb,by simp [spent]⟩
  | @snoc rs x pre post lhs rhs prev rule ih =>
    let r : Rule := (lhs,rhs)
    have sum : spent (rs++[r]) = spent rs + cost r := by simp [spent]
    have hb' : Enough (k+cost r+spent rs) w := by simpa [sum,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,r] using hb
    obtain ⟨u,ls,path,hu,hl,bu,tu⟩ := ih he (k+cost r) hb'
    obtain ⟨v,l,one,hr,hv,bv,tv⟩ := lift_one rule pre post u hu k bu
    refine ⟨v,ls++[l],path.snoc one,hv, by simp [hl,hr],bv,?_⟩
    change ticks v + spent (rs++[r]) = _
    rw [sum]; change ticks v + cost r = ticks u at tv; omega

private theorem body_inv (bs : Bits) {w : TWord}
    (h : erase w = bs.map PowerCliqueWQO.bit ++ [.R]) :
    ∃ k, w = bs.map Tok.bit ++ [.right k] := by
  induction bs generalizing w with
  | nil =>
    obtain ⟨a,t,rfl,ha,ht⟩ := List.map_eq_cons_iff.mp h
    obtain rfl := List.eq_nil_of_map_eq_nil ht
    obtain ⟨k,rfl⟩ := right_inv ha
    exact ⟨k,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,t,rfl,ha,ht⟩ := List.map_eq_cons_iff.mp h
    obtain rfl := binary_inv ha
    obtain ⟨k,rfl⟩ := ih ht
    exact ⟨k,rfl⟩

theorem closed_shape {w : TWord} {bs : Bits} (h : erase w = PowerCliqueWQO.closed bs) :
    ∃ k, w = closed bs k := by
  obtain ⟨a,t,rfl,ha,ht⟩ := List.map_eq_cons_iff.mp h
  obtain rfl := left_inv ha
  obtain ⟨k,rfl⟩ := body_inv bs ht
  exact ⟨k,rfl⟩

@[simp] theorem erase_closed (bs : Bits) (k : Nat) : erase (closed bs k) = PowerCliqueWQO.closed bs := by
  simp [closed, PowerCliqueWQO.closed, binaryPrefix, erase, List.map_map, Function.comp_def, Tok.erase]

@[simp] theorem ticks_closed (bs : Bits) (k : Nat) : ticks (closed bs k) = k := by
  have zero : ticks (bs.map Tok.bit) = 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change 0 + ticks (List.map Tok.bit bs) = 0
      simpa only [Nat.zero_add] using ih
  change ticks (Tok.left :: (bs.map Tok.bit ++ [.right k])) = k
  simp only [ticks, List.map_cons,List.sum_cons,Tok.ticks,Nat.zero_add]
  change ticks (bs.map Tok.bit ++ [.right k]) = k
  rw [ticks_append,zero,Nat.zero_add]
  simp [ticks,Tok.ticks]

@[simp] theorem enough_closed (bs : Bits) (k : Nat) : Enough k (closed bs k) := by
  intro j hj
  have eq : j=k := by simpa [closed, List.mem_map] using hj
  omega

private theorem normal_single (s : Tok) : LabelledDiamond.Normal Step [s] := by
  intro l t h
  cases h with | there _ h => cases h

private theorem no_redex_before (a : Tok) (bs : Bits) :
    LabelledDiamond.Normal Step (a :: (bs.map Tok.bit ++ [.right 0])) := by
  induction bs generalizing a with
  | nil =>
    intro l t h
    cases h with
    | here h => cases h
    | there _ h => exact normal_single (.right 0) _ _ h
  | cons b bs ih =>
    intro l t h
    cases h with
    | here h => cases h
    | there _ h => exact ih _ _ _ h

theorem closed_normal (bs : Bits) : LabelledDiamond.Normal Step (closed bs 0) :=
  no_redex_before .left bs

/-- The budget used by a binary-to-binary trace is exactly its count of dynamic
steps. The lifted terminal word is a genuine normal form. -/
theorem lift_closed {rs u v} (h : Traced rs (PowerCliqueWQO.closed u) (PowerCliqueWQO.closed v)) :
    ∃ ls, Path (closed u (spent rs)) ls (closed v 0) ∧ ls.map Label.rule = rs := by
  obtain ⟨w,ls,hp,he,hm,_,hc⟩ := lift_traced h (closed u (spent rs))
    (erase_closed _ _) 0 (by simp)
  obtain ⟨k,rfl⟩ := closed_shape he
  simp only [ticks_closed] at hc
  have hz : k=0 := by omega
  subst k
  exact ⟨ls,hp,hm⟩

/-- Ordinary paths with a common binary start and equal dynamic counts agree in
all eleven rule multiplicities, even when their raw schedules differ. -/
theorem ordinary_unique {rs ss u v v'}
    (p : Traced rs (PowerCliqueWQO.closed u) (PowerCliqueWQO.closed v))
    (q : Traced ss (PowerCliqueWQO.closed u) (PowerCliqueWQO.closed v'))
    (clock : spent rs = spent ss) :
    PowerCliqueWQO.closed v = PowerCliqueWQO.closed v' ∧ rs.Perm ss := by
  obtain ⟨as,pa,ha⟩ := lift_closed p
  obtain ⟨bs,pb,hb⟩ := lift_closed q
  rw [← clock] at pb
  obtain ⟨eq,perm⟩ := LabelledDiamond.unique diamond pa pb (closed_normal v) (closed_normal v')
  refine ⟨by simpa only [erase_closed] using congrArg erase eq, ?_⟩
  rw [← ha, ← hb]
  exact perm.map Label.rule

theorem ordinary_histogram {rs ss u v v'}
    (p : Traced rs (PowerCliqueWQO.closed u) (PowerCliqueWQO.closed v))
    (q : Traced ss (PowerCliqueWQO.closed u) (PowerCliqueWQO.closed v'))
    (clock : spent rs = spent ss) : rs.Perm ss := (ordinary_unique p q clock).2

end ClockedYAH

import BoundaryChambers
import LinearMiddle
import MiddleRectangle
import SwapLower

namespace DegreeClassification
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open DeletedDiamond (Allow lookup)
abbrev P (s : List Rule) := DeletedDiamond.Path (· ∈ s)
abbrev f0 := internalRule false .zero
abbrev t2 := internalRule true .two

def HasRectangle (s : List Rule) : Prop :=
  f0 ∈ s ∨ t2 ∈ s ∨ [MiddleRectangle.f1,MiddleRectangle.f2,MiddleRectangle.t0,MiddleRectangle.t1] ⊆ s

instance (s : List Rule) : Decidable (HasRectangle s) := by unfold HasRectangle; infer_instance

def Proper (s : List Rule) : Prop := ∃ ban∈rules, ban∉s

theorem upper_quadratic {s : List Rule} (proper : Proper s) {w rs z} (p : P s w rs z) :
    rs.length ≤ 801*(w.length*(w.length+1)) := by
  obtain ⟨ban,mem,abs⟩ := proper
  exact DeletionBound.all_words ban mem p.traced.1 (fun h => abs (p.traced.2 ban h))

theorem upper_linear {s : List Rule} (small : ¬ HasRectangle s) {w rs z} (p : P s w rs z) :
    rs.length ≤ 104*w.length := by
  classical
  have imp (q : Rule) (h : q∉s) : q∉rs := fun hit => h (p.traced.2 q hit)
  have no0 : f0 ∉ rs := imp _ (fun h => small (.inl h))
  have no2 : t2 ∉ rs := imp _ (fun h => small (.inr (.inl h)))
  have miss : MiddleRectangle.f1 ∉ rs ∨ MiddleRectangle.f2 ∉ rs ∨
      MiddleRectangle.t0 ∉ rs ∨ MiddleRectangle.t1 ∉ rs := by
    by_cases h1 : MiddleRectangle.f1 ∈ rs <;> try exact .inl h1
    by_cases h2 : MiddleRectangle.f2 ∈ rs <;> try exact .inr (.inl h2)
    by_cases h3 : MiddleRectangle.t0 ∈ rs <;> try exact .inr (.inr (.inl h3))
    by_cases h4 : MiddleRectangle.t1 ∈ rs <;> try exact .inr (.inr (.inr h4))
    exact False.elim (small (.inr (.inr (by simp [p.traced.2 _ h1,p.traced.2 _ h2,p.traced.2 _ h3,p.traced.2 _ h4]))))
  have bound := LinearMiddle.length_bound p.traced.1 no0 no2 miss
  have events := BoundaryLinear.global_bound p.traced.1 f0 (by decide) no0
  change CanonicalHorizon.growthCount rs + ClockedYAH.spent rs ≤ _ at events
  change rs.length ≤ 4*(w.length+(CanonicalHorizon.growthCount rs + ClockedYAH.spent rs)) at bound
  omega

private theorem balanced (n : Nat) : (n/2)*(n - n/2)=n*n/4 := by
  let k := n/2
  have two : n=k+k ∨ n=k+k+1 := by dsimp [k]; omega
  change k*(n-k)=n*n/4
  rcases two with even|odd
  · rw [show n-k=k by omega,even]
    simp only [Nat.add_mul,Nat.mul_add]; omega
  · rw [show n-k=k+1 by omega,odd]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega

private theorem comm_lower (s : List Rule) (x y : Sym) (hr : lookup x y=some [y,x])
    (mem : SwapLower.swapRule x y ∈ s) (n : Nat) :
    ∃ src dst labels, src.length=n ∧ dst.length=n ∧ labels.length=n*n/4 ∧ P s src labels dst := by
  have h := SwapLower.rectangle (allow := (·∈s)) hr mem (n/2) (n-n/2)
  refine ⟨_,_,_,?_,?_,?_,h⟩
  · simp; omega
  · simp; omega
  · simpa only [List.length_replicate] using balanced n

/-- Each sufficient rectangle mechanism attains floor(n²/4), even on marker-free inputs. -/
theorem lower_quadratic {s : List Rule} (big : HasRectangle s) (n : Nat) :
    ∃ (src dst : Word) (labels : List Rule), src.length=n ∧ dst.length=n ∧
      labels.length=n*n/4 ∧ P s src labels dst := by
  rcases big with h|h|core
  · exact comm_lower s f d0 rfl h n
  · exact comm_lower s t d2 rfl h n
  · obtain ⟨u,v,rs,hu,hv,hl,p⟩ := MiddleRectangle.balanced_lower n
    exact ⟨u,v,rs,hu,hv,hl,DeletedDiamond.of_traced p.traced.1 (fun q hq => core (p.traced.2 q hq))⟩

private def copies (k : Nat) (w : Word) := (List.replicate k w).flatten

private theorem copies_len (k : Nat) (w : Word) : (copies k w).length=k*w.length := by
  induction k with
  | zero => simp [copies]
  | succ k _ => simp [copies,List.replicate_succ,Nat.succ_mul,Nat.add_comm]

private theorem independent_redexes {s : List Rule} (q : Rule) (official : q∈rules) (ok : q∈s) (k : Nat) :
    P s (copies k q.1) (List.replicate k q) (copies k q.2) := by
  obtain ⟨a,b,eq,h⟩ := DeletedDiamond.rules_lookup official
  obtain ⟨lhs,rhs⟩ := q
  change lhs=[a,b] at eq
  subst lhs
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    have step : DeletedDiamond.Step (·∈s) ([a,b]++copies k [a,b]) ([a,b],rhs) (rhs++copies k [a,b]) :=
      .here h ok
    simpa [copies,List.replicate_succ] using LabelledDiamond.Path.cons step (ih.prefix rhs)

/-- Any available literal rule supplies at least floor(n/2) steps from at most n letters. -/
theorem lower_linear {s : List Rule} (live : ∃ q∈rules, q∈s) (n : Nat) :
    ∃ (src dst : Word) (labels : List Rule), src.length ≤ n ∧ labels.length=n/2 ∧ P s src labels dst := by
  obtain ⟨q,hq,mem⟩ := live
  have p := independent_redexes q hq mem (n/2)
  obtain ⟨a,b,eq,_⟩ := DeletedDiamond.rules_lookup hq
  refine ⟨_,_,_,?_,List.length_replicate,p⟩
  rw [copies_len,eq]; simp; omega

theorem empty_trace {w rs z} (p : P [] w rs z) : rs=[] := by
  cases p with
  | nil => rfl
  | cons step _ => exact False.elim (List.not_mem_nil step.traced.2)

inductive Grade where | empty | linear | quadratic | full deriving DecidableEq, BEq

def grade (s : List Rule) : Grade :=
  if s.isEmpty then .empty else if rules.all (fun r => s.contains r) then .full
  else if HasRectangle s then .quadratic else .linear

def subsystems : List Rule → List (List Rule)
  | [] => [[]]
  | q::rest =>
    let sub := subsystems rest
    sub ++ sub.map (q::·)


/-- For any predicate on the literal rule table the enumeration contains that
exact subsystem in the table's canonical order. -/
theorem filter_is_enumerated (keep : Rule → Bool) (qs : List Rule) :
    qs.filter keep ∈ subsystems qs := by
  induction qs with
  | nil => simp [subsystems]
  | cons q qs ih =>
    cases h : keep q <;> simp [h,subsystems,ih]

theorem enumeration_nodup (qs : List Rule) (hd : qs.Nodup) :
    (subsystems qs).Nodup := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have step : ∀ l ∈ subsystems qs, q ∉ l := by
      have sub (ls : List Rule) : ∀ u ∈ subsystems ls, u ⊆ ls := by
        induction ls with
        | nil => simp [subsystems]
        | cons a t rec =>
          intro u hu
          rcases List.mem_append.mp hu with hm|hm
          · exact List.Subset.trans (rec _ hm) (List.subset_cons_self a t)
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
            exact List.cons_subset_cons _ (rec v hv)
      exact fun _ h hq => (List.nodup_cons.mp hd).1 (sub qs _ h hq)
    have old := ih (List.nodup_cons.mp hd).2
    apply List.nodup_append.mpr
    refine ⟨old,?_,?_⟩
    · exact old.map (q::·) (fun _ _ h e => h (List.cons.inj e).2)
    · intro u hu v mem eq
      subst v
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      exact step _ hu (.head _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_counts :
    let grades := (subsystems rules).map grade
    grades.count .empty = 1 ∧ grades.count .linear = 479 ∧
    grades.count .quadratic = 1567 ∧ grades.count .full = 1 := by decide +kernel

end DegreeClassification

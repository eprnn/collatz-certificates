import TRBudget

namespace TRGlobal
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open ClosedFRSimulation (render decode closeWord)

def Saturated : List ClosedFR.Digit → Prop
  | [] => True
  | .bin _ :: _ => False
  | .ter _ :: ds => Saturated ds ∧ ClosedFR.width (ClosedFR.value ds)=term ds.length

theorem prep_tie (ds : List ClosedFR.Digit) : ClosedFR.prep ds=U ds.length ↔ Saturated ds := by
  induction ds with
  | nil => simp [ClosedFR.prep,U,Saturated]
  | cons d ds ih =>
    have ub := (ClosedFR.value_bounds ds).2
    have le := prep_le ds
    have width := ClosedFR.width_mono (show ClosedFR.value ds ≤ Peak ds.length by dsimp [Peak]; omega)
    change ClosedFR.width (ClosedFR.value ds) ≤ term ds.length at width
    have positive := term_ge ds.length
    cases d with
    | bin d =>
      change ClosedFR.prep ds=U ds.length+term ds.length ↔ False
      constructor
      · intro same
        have strict : U ds.length < U ds.length+term ds.length := Nat.lt_add_of_pos_right (by omega)
        exact (Nat.not_lt_of_ge (same ▸ le)) strict
      · exact False.elim
    | ter d =>
      change ClosedFR.width (ClosedFR.value ds)+ClosedFR.prep ds=U ds.length+term ds.length ↔
        Saturated ds ∧ _
      rw [←ih]; omega

/-- After cutting at every permanent separator, the only pieces containing L
are left-open Lw and closed LwR, with a five-digit payload. -/
private theorem pieces (w : Word) :
    (L∉w) ∨ (∃ d, ClosedFRSimulation.Digits d ∧ w=L::d) ∨
    (∃ d, ClosedFRSimulation.Digits d ∧ w=closeWord d) ∨ Chambers.Splits w := by
  by_cases cut : Chambers.Splits w
  · exact .inr (.inr (.inr cut))
  by_cases l : L∈w
  · have front (u v : Word) (eq : w=u++L::v) : u=[] := by
      by_cases empty : u=[]
      · exact empty
      · exact (cut ⟨u,L::v,empty,by simp,eq,.inl rfl⟩).elim
    by_cases r : R∈w
    · rcases Chambers.classify w with side | ⟨ds,clean,eq⟩ | splits
      · exact ((side.elim (fun h => h l) (fun h => h r))).elim
      · exact .inr (.inr (.inl ⟨ds,clean,eq⟩))
      · contradiction
    · obtain ⟨u,d,eq⟩ := List.mem_iff_append.mp l
      obtain rfl := front u d eq
      have source : w=L::d := eq
      have cleanL : L∉d := by
        intro hit
        obtain ⟨x,y,ex⟩ := List.mem_iff_append.mp hit
        have impossible := front (L::x) y (by simp [source,ex])
        contradiction
      exact .inr (.inl ⟨d,⟨cleanL,fun hr => r (source ▸ List.mem_cons_of_mem _ hr)⟩,source⟩)
  · exact .inl l

private theorem quarter_le (n : Nat) : n*n/4 ≤ U (n-1) := by
  by_cases big : 3≤n
  · exact Nat.le_of_lt (quarter_strict _ big)
  · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide +kernel

/-- Attaining the bound at size at least three forces a single open left
marker, followed by a saturated all-ternary payload. -/
theorem sharp {w rs z} (p : Path w rs z) :
    rs.length≤U (w.length-1) ∧ (3≤w.length → rs.length=U (w.length-1) →
      ∃ ds, w=L::render ds ∧ Saturated ds) := by
  rcases pieces w with left | ⟨d,clean,eq⟩ | ⟨d,clean,eq⟩ | ⟨a,b,ha,hb,eq,cut⟩
  · have quarter := no_left_quarter p left
    exact ⟨Nat.le_trans quarter (quarter_le _), fun large same =>
      False.elim ((Nat.not_lt_of_ge (same ▸ quarter)) (quarter_strict _ large))⟩
  · let ds:=decode d
    have enc : render ds=d := ClosedFRSimulation.render_decode _ clean
    have lens : ds.length=d.length := by simp [ds,ClosedFRSimulation.decode]
    have n : w.length-1=ds.length := by rw [eq]; simp [lens]
    have run : Path (L::render ds) rs z := by rw [enc,←eq]; exact p
    have cost := (left_exact ds).2 rs z run
    have bound := prep_le ds
    rw [n]
    exact ⟨Nat.le_trans cost bound,fun _ e => ⟨ds,by rw [enc,eq],(prep_tie ds).mp (by omega)⟩⟩
  · let ds:=decode d
    have enc : render ds=d := ClosedFRSimulation.render_decode _ clean
    have lens : ds.length=d.length := by simp [ds,ClosedFRSimulation.decode]
    have n : w.length-1=ds.length+1 := by rw [eq]; simp [closeWord,lens]
    have run : Path (closeWord (render ds)) rs z := by rw [enc,←eq]; exact p
    have loss := closed_strict ds run
    rw [n]; exact ⟨by omega,by omega⟩
  · obtain ⟨x,y,as,bs,_,pa,pb,perm⟩ := Chambers.split_path a b cut (eq ▸ p)
    have l := (sharp pa).1
    have r := (sharp pb).1
    have ap := List.length_pos_iff.mpr ha
    have bp := List.length_pos_iff.mpr hb
    have loss := split_strict ap bp
    rw [perm.length_eq,List.length_append,eq,List.length_append]
    exact ⟨by omega,by omega⟩
termination_by w.length
decreasing_by
  all_goals
    have width : w.length=a.length+b.length := by rw [eq,List.length_append]
    have ap := List.length_pos_iff.mpr ha
    have bp := List.length_pos_iff.mpr hb
    omega

def IsHeight (w : Word) (n : Nat) : Prop :=
  (∃ (rs : List Rule) (z : Word), rs.length=n ∧ Path w rs z ∧ Normal z) ∧
    ∀ (rs : List Rule) (z : Word), Path w rs z → rs.length ≤ n

/-- On a closed payload the dynamic phase consists precisely of the trailing
binary zeroes of its positive integer. Each halving costs one literal fR step. -/
theorem closed_height (ds : List ClosedFR.Digit) :
    IsHeight (closeWord (render ds)) (ClosedFR.prep ds+trailingZeros (encode (ClosedFR.value ds))) := by
  obtain ⟨qs,len,p⟩ := convert ds
  obtain ⟨ts,z,sz,rest,norm⟩ := binary_exact (encode (ClosedFR.value ds))
  have whole : Path (closeWord (render ds)) (qs++ts) z := (p.suffix [R]).trans rest
  have total : (qs++ts).length = ClosedFR.prep ds + trailingZeros (encode (ClosedFR.value ds)) :=
    by simp [len,sz]
  exact ⟨⟨_,_,total,whole,norm⟩,fun rs y q => total ▸ DeletedDiamond.prefix_length whole norm q⟩

theorem cap {N : Nat} {w rs z} (size : w.length≤N) (p : Path w rs z) :
    rs.length ≤ U (N-1) := Nat.le_trans (sharp p).1 (U_mono (by omega))

theorem all_twos (m : Nat) : render (twos m) = List.replicate m d2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have eq : twos (m+1)=.ter 2 :: twos m := List.replicate_succ
    have e : render (.ter 2::twos m) = render (twos m) ++ [d2] := by simp [render]; rfl
    rw [eq,e,ih]
    exact (List.replicate_append_replicate (n:=m) (m:=1)).symm.symm

theorem left_height (ds : List ClosedFR.Digit) : IsHeight (L::render ds) (ClosedFR.prep ds) := left_exact ds

theorem all_sizes (N : Nat) :
    (∀ (w : Word) (rs : List Rule) (z : Word), w.length≤N → Path w rs z → rs.length≤U (N-1)) ∧
    ∃ (w : Word), w.length=N ∧ IsHeight w (U (N-1)) := by
  refine ⟨fun _ _ _ l q => cap l q,?_⟩
  cases N with
  | zero =>
    have norm : Normal [] := by intro r y st; cases st
    exact ⟨[],rfl,⟨⟨[],[],rfl,.nil _,norm⟩,fun rs z q => cap (by decide : ([]:Word).length≤0) q⟩⟩
  | succ m =>
    have h := left_height (twos m)
    rw [all_twos,(two_values m).2] at h
    exact ⟨L::List.replicate m d2,by simp,h⟩

theorem winner (m : Nat) : IsHeight (L::List.replicate m d2) (U m) := by
  have h := left_height (twos m)
  rwa [all_twos,(two_values m).2] at h

#print axioms sharp
#print axioms all_sizes
#print axioms winner

end TRGlobal

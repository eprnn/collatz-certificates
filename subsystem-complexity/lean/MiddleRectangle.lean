import DeletedDiamond

namespace MiddleRectangle
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage DeletedDiamond

abbrev f1 : Rule := ([f,d1],[d0,t])
abbrev f2 : Rule := ([f,d2],[d1,f])
abbrev t0 : Rule := ([t,d0],[d1,t])
abbrev t1 : Rule := ([t,d1],[d2,f])

def middle (r : Rule) : Prop := r ∈ [f1,f2,t0,t1]
instance (r : Rule) : Decidable (middle r) := inferInstanceAs (Decidable (r ∈ [f1,f2,t0,t1]))

/-- Phase q represents the numerator q+1 of a fraction with denominator 5. -/
abbrev Phase := Fin 4

inductive Radix where | two | three deriving DecidableEq
open Radix

def digit : Radix → Phase → Sym
  | two, q => #[f,f,t,t][q]
  | three, q => #[d0,d1,d1,d2][q]

def advance : Radix → Phase → Phase
  | two, q => #[1,3,0,2][q]
  | three, q => #[2,0,3,1][q]

def code (q : Phase) : List Radix → Word
  | [] => []
  | r :: rs => digit r q :: code (advance r q) rs

def tile (q : Phase) : Rule :=
  ([digit two q,digit three (advance two q)], [digit three q,digit two (advance three q)])

private theorem phase_commute : ∀ q : Phase,
    advance three (advance two q) = advance two (advance three q) := by decide +kernel

private theorem legal : ∀ q : Phase, middle (tile q) ∧
    lookup (digit two q) (digit three (advance two q)) = some (tile q).2 := by decide +kernel

/-- All right contexts and starting phases are permitted. -/
def Moves (n : Nat) (u v : List Radix) : Prop :=
  ∀ (q : Phase) (tail : List Radix), ∃ labels : List Rule, labels.length=n ∧
    DeletedDiamond.Path middle (code q (u++tail)) labels (code q (v++tail))

private theorem stay (u : List Radix) : Moves 0 u u := fun _ _ => ⟨[],rfl,.nil _⟩

private theorem single : Moves 1 [two,three] [three,two] := by
  intro q tail
  refine ⟨[tile q],rfl,.cons ?_ (.nil _)⟩
  simp only [List.cons_append,List.nil_append,code,phase_commute]
  exact .here (legal q).2 (legal q).1

private theorem Moves.prepend {n u v} (h : Moves n u v) (p : List Radix) :
    Moves n (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons r p ih =>
    intro q tail
    obtain ⟨ls,len,run⟩ := ih (advance r q) tail
    exact ⟨ls,len,by simpa [code] using run.prefix [digit r q]⟩

private theorem Moves.append {n u v} (h : Moves n u v) (p : List Radix) :
    Moves n (u++p) (v++p) := by
  intro q tail
  simpa only [List.append_assoc] using h q (p++tail)

private theorem Moves.chain {n m u v w} (h : Moves n u v) (j : Moves m v w) :
    Moves (n+m) u w := by
  intro q tail
  obtain ⟨as,ha,p⟩ := h q tail
  obtain ⟨bs,hb,t⟩ := j q tail
  exact ⟨as++bs,by simp [ha,hb],p.trans t⟩

private theorem row (b : Nat) :
    Moves b (two::List.replicate b three) (List.replicate b three ++ [two]) := by
  induction b with
  | zero => exact stay [two]
  | succ b ih =>
    have h := (single.append (List.replicate b three)).chain (ih.prepend [three])
    simpa [List.replicate_succ,Nat.add_comm] using h

theorem rectangles (a b : Nat) :
    Moves (a*b) (List.replicate a two ++ List.replicate b three)
      (List.replicate b three ++ List.replicate a two) := by
  induction a with
  | zero => simpa using stay (List.replicate b three)
  | succ a ih =>
    have head := ih.prepend [two]
    have tail := (row b).append (List.replicate a two)
    have fixed : Moves b ([two] ++ (List.replicate b three ++ List.replicate a two))
        ((List.replicate b three ++ [two]) ++ List.replicate a two) := by simpa using tail
    simpa [List.replicate_succ,List.append_assoc,Nat.succ_mul] using head.chain fixed

theorem code_length (q : Phase) (rs : List Radix) : (code q rs).length=rs.length := by
  induction rs generalizing q with
  | nil => rfl
  | cons r rs ih => simp [code,ih]

/-- Every a by b rectangle consists of exactly a*b literal rewrites; the
source is an explicit word with a binary digits followed by b ternary digits. -/
theorem arbitrary_rectangle (q : Phase) (a b : Nat) :
    ∃ labels : List Rule, labels.length=a*b ∧
    DeletedDiamond.Path middle (code q (List.replicate a two ++ List.replicate b three))
      labels (code q (List.replicate b three ++ List.replicate a two)) := by
  simpa using rectangles a b q []

def block : Radix → Word
  | two => [f,f,t,t]
  | three => [d0,d1,d2,d1]

def copies (w : Word) : Nat → Word
  | 0 => []
  | k+1 => w ++ copies w k

private theorem four (z : Radix) (tail : List Radix) :
    code 0 (List.replicate 4 z ++ tail) = block z ++ code 0 tail := by cases z <;> rfl

private theorem blocks (z : Radix) (k : Nat) (tail : List Radix) :
    code 0 (List.replicate (4*k) z ++ tail) = copies (block z) k ++ code 0 tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ex : List.replicate (4*(k+1)) z = List.replicate 4 z ++ List.replicate (4*k) z := by
      rw [List.replicate_append_replicate]; congr 1; omega
    rw [ex,List.append_assoc,four,ih,copies,List.append_assoc]

private theorem two_blocks (z z' : Radix) (a b : Nat) :
    code 0 (List.replicate (4*a) z ++ List.replicate (4*b) z') =
      copies (block z) a ++ copies (block z') b := by
  rw [blocks]
  exact congrArg (copies (block z) a ++ ·) (by simpa [code] using blocks z' b [])

/-- The shortest periodic pair found, fftt and 0121, gives literal returns on
arbitrary repetitions. Each of the a*b individual block crossings costs 16. -/
theorem periodic_rectangle (a b : Nat) :
    ∃ labels : List Rule, labels.length=16*(a*b) ∧
      DeletedDiamond.Path middle (copies (block two) a ++ copies (block three) b) labels
        (copies (block three) b ++ copies (block two) a) := by
  obtain ⟨ls,len,h⟩ := arbitrary_rectangle 0 (4*a) (4*b)
  refine ⟨ls,?_,by simpa only [two_blocks] using h⟩
  rw [len]
  ac_rfl

/-- Literal trace for fftt 0121 -> 0121 fftt, crossing the ternary digits
from left to right. Each redex position is counted in the current word. -/
def returnLabels : List Rule :=
  [t0,t1,f2,f1, t1,f2,f1,t0, f2,f1,t0,t1, f1,t0,t1,f2]

theorem literal_return : DeletedDiamond.Path middle (block two ++ block three) returnLabels
    (block three ++ block two) := by
  refine .cons (.there _ (.there _ (.there _ (.here rfl (by decide +kernel))))) ?_
  refine .cons (.there _ (.there _ (.here rfl (by decide +kernel)))) ?_
  refine .cons (.there _ (.here rfl (by decide +kernel))) ?_
  refine .cons (.here rfl (by decide +kernel)) ?_
  refine .cons (.there _ (.there _ (.there _ (.there _ (.here rfl (by decide +kernel)))))) ?_
  refine .cons (.there _ (.there _ (.there _ (.here rfl (by decide +kernel))))) ?_
  refine .cons (.there _ (.there _ (.here rfl (by decide +kernel)))) ?_
  refine .cons (.there _ (.here rfl (by decide +kernel))) ?_
  refine .cons (.there _ (.there _ (.there _ (.there _ (.there _ (.here rfl (by decide +kernel))))))) ?_
  refine .cons (.there _ (.there _ (.there _ (.there _ (.here rfl (by decide +kernel)))))) ?_
  refine .cons (.there _ (.there _ (.there _ (.here rfl (by decide +kernel))))) ?_
  refine .cons (.there _ (.there _ (.here rfl (by decide +kernel)))) ?_
  refine .cons (.there _ (.there _ (.there _ (.there _ (.there _ (.there _ (.here rfl (by decide +kernel)))))))) ?_
  refine .cons (.there _ (.there _ (.there _ (.there _ (.there _ (.here rfl (by decide +kernel))))))) ?_
  refine .cons (.there _ (.there _ (.there _ (.there _ (.here rfl (by decide +kernel)))))) ?_
  refine .cons (.there _ (.there _ (.there _ (.here rfl (by decide +kernel))))) ?_
  exact .nil _

/-- Balanced rectangles attain the integer floor(n²/4) for each source length. -/
theorem balanced_lower (n : Nat) :
    ∃ (src dst : Word) (ls : List Rule), src.length=n ∧ dst.length=n ∧ ls.length=n*n/4 ∧
      DeletedDiamond.Path middle src ls dst := by
  let k := n/2
  have two : n=k+k ∨ n=k+k+1 := by dsimp [k]; omega
  rcases two with even | odd
  · obtain ⟨ls,len,h⟩ := arbitrary_rectangle 0 k k
    refine ⟨_,_,ls,?_,?_,?_,h⟩
    · simpa only [code_length,List.length_append,List.length_replicate] using even.symm
    · simpa only [code_length,List.length_append,List.length_replicate] using even.symm
    · rw [len,even]; simp only [Nat.add_mul,Nat.mul_add]; omega
  · obtain ⟨ls,len,h⟩ := arbitrary_rectangle 0 k (k+1)
    refine ⟨_,_,ls,?_,?_,?_,h⟩
    · simp only [code_length,List.length_append,List.length_replicate]; omega
    · simp only [code_length,List.length_append,List.length_replicate]; omega
    · rw [len,odd]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega

/-- Evaluate mixed-radix digits from left to right. -/
private def addDigit : Sym → Nat → Nat
  | f,n => 2*n | t,n => 2*n+1
  | d0,n => 3*n | d1,n => 3*n+1 | d2,n => 3*n+2
  | _,n => n

private def value : Word → Nat → Nat
  | [], n => n
  | d::ds, n => value ds (addDigit d n)

private theorem step_value {x r y} (h : DeletedDiamond.Step middle x r y) :
    ∀ n, value x n = value y n := by
  induction h with
  | @here a b out tail look ok =>
    intro n
    simp only [middle,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with h | h | h | h <;> cases h <;>
      exact congrArg (value tail) (by simp only [addDigit]; omega)
  | there a h ih => exact fun n => ih (addDigit a n)

private theorem path_value {x rs y} (h : DeletedDiamond.Path middle x rs y) :
    value x 0 = value y 0 := by
  induction h with
  | nil => rfl
  | cons st _ ih => exact (step_value st 0).trans ih

private def canStep : Word → Bool
  | a::b::ds => ((lookup a b).any (fun out => decide (middle ([a,b],out)))) || canStep (b::ds)
  | _ => false

private theorem enabled {x r y} (h : DeletedDiamond.Step middle x r y) : canStep x=true := by
  induction h with
  | @here a b out tail look ok => simp [canStep,look,ok]
  | @there u r v d st ih =>
    cases u with
    | nil => cases st
    | cons b tail => simp [canStep,ih]

private theorem path_enabled {x rs y} (p : DeletedDiamond.Path middle x rs y) (hn : rs ≠ []) :
    canStep x=true := by
  cases p with
  | nil => contradiction
  | cons h _ => exact enabled h

private def alphabet : Radix → List Sym
  | two => [f,t]
  | three => [d0,d1,d2]

private def digitWords (r : Radix) : Nat → List Word
  | 0 => [[]]
  | k+1 => (alphabet r).flatMap (fun d => (digitWords r k).map (d::·))

private theorem words_mem (r : Radix) (w : Word) (hs : ∀ d ∈ w, d ∈ alphabet r) :
    w ∈ digitWords r w.length := by
  induction w with
  | nil => simp [digitWords]
  | cons d w ih =>
    apply List.mem_flatMap.mpr
    exact ⟨d,hs d (by simp),List.mem_map.mpr ⟨w,ih (fun x hx => hs x (by simp [hx])),rfl⟩⟩

private def obstruction (a b : Nat) : Bool :=
  (digitWords two a).all fun u => (digitWords three b).all fun v =>
    !(value (u++v) 0 == value (v++u) 0) || !(canStep (u++v))

private theorem obstruction_small : ∀ a b : Fin 8,
    0<a.val → 0<b.val → a.val+b.val<8 → obstruction a b=true := by decide +kernel

/-- No shorter nonempty binary/ternary block pair admits a positive-length
returning swap under the four middle rules. -/
theorem shortest_return (u v : Word) (labels : List Rule) (hu : 0<u.length) (hv : 0<v.length)
    (bu : ∀ x ∈ u, x=f ∨ x=t) (tv : ∀ x ∈ v, x=d0 ∨ x=d1 ∨ x=d2)
    (hl : labels ≠ []) (p : DeletedDiamond.Path middle (u++v) labels (v++u)) :
    8 ≤ u.length+v.length := by
  apply Classical.byContradiction
  intro small
  have sm : u.length+v.length<8 := by omega
  have chk := obstruction_small ⟨u.length,by omega⟩ ⟨v.length,by omega⟩ hu hv sm
  have um := words_mem two u (by simpa [alphabet] using bu)
  have vm := words_mem three v (by simpa [alphabet] using tv)
  simp only [obstruction,List.all_eq_true] at chk
  have ob := chk u um v vm
  have same := path_value p
  have active := path_enabled p hl
  simp [same,active] at ob

#print axioms shortest_return
#print axioms balanced_lower
#print axioms arbitrary_rectangle
#print axioms periodic_rectangle
#print axioms literal_return

end MiddleRectangle

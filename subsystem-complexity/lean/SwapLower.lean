import DeletedDiamond

namespace SwapLower
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage DeletedDiamond

abbrev swapRule (x y : Sym) : Rule := ([x,y],[y,x])

private theorem one_cross {allow : Allow} {x y : Sym}
    (look : lookup x y = some [y,x]) (ok : allow (swapRule x y)) (b : Nat) :
    Path allow (x :: List.replicate b y) (List.replicate b (swapRule x y))
      (List.replicate b y ++ [x]) := by
  induction b with
  | zero => exact .nil _
  | succ b ih =>
    simp only [List.replicate_succ,List.cons_append]
    exact .cons (.here look ok) (by simpa using ih.prefix [y])

theorem rectangle {allow : Allow} {x y : Sym}
    (look : lookup x y = some [y,x]) (ok : allow (swapRule x y)) (a b : Nat) :
    Path allow (List.replicate a x ++ List.replicate b y) (List.replicate (a*b) (swapRule x y))
      (List.replicate b y ++ List.replicate a x) := by
  induction a with
  | zero => simp only [List.replicate_zero,List.nil_append,List.append_nil,Nat.zero_mul]; exact .nil _
  | succ a ih =>
    have first := ih.prefix [x]
    have last := (one_cross look ok b).suffix (List.replicate a x)
    have middle : Path allow ([x] ++ (List.replicate b y ++ List.replicate a x))
        (List.replicate b (swapRule x y)) ((List.replicate b y ++ [x]) ++ List.replicate a x) := by
      simpa only [List.singleton_append,List.cons_append,List.nil_append] using last
    simpa only [Nat.succ_mul, List.replicate_append_replicate, List.replicate_succ,
      List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using first.trans middle

/-- Select the surviving commuting pair from the original literal rules. -/
def letters (deleted : Rule) : Sym × Sym :=
  if deleted = swapRule f d0 then (t,d2) else (f,d0)

private theorem surviving (deleted : Rule) :
    lookup (letters deleted).1 (letters deleted).2 = some [(letters deleted).2,(letters deleted).1] ∧
    swapRule (letters deleted).1 (letters deleted).2 ≠ deleted := by
  by_cases h : deleted = swapRule f d0
  · subst deleted; decide +kernel
  · simp only [letters,ite_eq_right h]
    exact ⟨rfl,Ne.symm h⟩

/-- An explicit rectangular crossing survives any single literal deletion.
The source and target both have length a+b, with exactly a*b literal steps. -/
theorem deleted_rectangle (deleted : Rule) (a b : Nat) :
    let x := (letters deleted).1
    let y := (letters deleted).2
    Path (· ≠ deleted) (List.replicate a x ++ List.replicate b y)
      (List.replicate (a*b) (swapRule x y)) (List.replicate b y ++ List.replicate a x) :=
  rectangle (surviving deleted).1 (surviving deleted).2 a b

theorem quadratic_lower (deleted : Rule) (a b : Nat) :
    ∃ (src dst : Word) (labels : List Rule), src.length=a+b ∧ dst.length=a+b ∧ labels.length=a*b ∧
      Path (· ≠ deleted) src labels dst := by
  refine ⟨_,_,_,?_,?_,?_,deleted_rectangle deleted a b⟩ <;> simp [Nat.add_comm]

/-- Balanced blocks give a path of length floor(n²/4) at every source length n. -/
theorem balanced_lower (deleted : Rule) (n : Nat) :
    ∃ (src dst : Word) (labels : List Rule), src.length=n ∧ dst.length=n ∧
      labels.length=n*n/4 ∧ Path (· ≠ deleted) src labels dst := by
  let k := n/2
  have two : n=k+k ∨ n=k+k+1 := by dsimp [k]; omega
  rcases two with even | odd
  · obtain ⟨x,y,rs,hx,hy,hr,hp⟩ := quadratic_lower deleted k k
    refine ⟨x,y,rs,hx.trans even.symm,hy.trans even.symm,?_,hp⟩
    rw [hr,even]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  · obtain ⟨x,y,rs,hx,hy,hr,hp⟩ := quadratic_lower deleted k (k+1)
    refine ⟨x,y,rs,by omega,by omega,?_,hp⟩
    rw [hr,odd]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

#print axioms quadratic_lower
#print axioms balanced_lower

end SwapLower

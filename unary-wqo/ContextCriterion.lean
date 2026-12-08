import UnaryBarrier
import Subfamily

namespace UnaryBarrier
open MatrixBarriers

/-- Leftmost-first words receive an exterior suffix; rightmost-first words
    receive an exterior prefix. Both endpoints receive the same word. -/
def exterior {S : Type} : Direction → List S → List S → List S
  | .lr, core, wrap => core++wrap
  | .rl, core, wrap => wrap++core

theorem subfamily_criterion {S X : Type} [Nonempty X] {d R W I} (M : @Model S X d R W I)
    (good : Good W) (a : Nat → List S) (r : Rule S)
    (hit : UnarySubfamily.HitsEverySubfamily (fun i j =>
      ∃ s, RewWith R r (exterior d (a i) s) (exterior d (a j) s))) :
    ¬∀ x, W.lt (eval d I r.2 x) (eval d I r.1 x) := by
  intro strict
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,j,_,⟨s,path⟩,cmp⟩ := UnarySubfamily.goodEdge (R := W.le) (fun ⦃_ _ _⦄ h₁ h₂ => W.trans h₁ h₂) good hit (fun i => eval d I (a i) x)
  apply marked_excludes M path strict x
  cases d with
  | lr =>
    simp only [exterior,eval,List.reverse_append,fold_append]
    exact fold_preserves I W.le M.weakMono s.reverse cmp
  | rl =>
    simp only [exterior,eval,fold_append]
    exact fold_preserves I W.le M.weakMono s cmp

/-- Schaeffer's seven-rule system L, using the existing all-rule trace. -/
theorem schaeffer_all {X : Type} [Nonempty X] (d : Direction) (W : OrderData X)
    (good : Good W) (I : CollatzL.LSym → X → X) (M : Model d CollatzL.collatzLRules W I)
    (r : Rule CollatzL.LSym) (hr : r∈CollatzL.collatzLRules) :
    ¬ ∀ x, W.lt (eval d I r.2 x) (eval d I r.1 x) := by
  apply no_unary M good [.L] [.R] .i r
  intro i t ht
  let k := i+2
  let m := t*k-1
  have prod : k≤t*k := Nat.le_mul_of_pos_left _ ht
  have hn : i≤64*m+58 := by dsimp [m,k] at *; omega
  refine ⟨64*m+58,17*k,hn,?_⟩
  have eq : 64*m+58+t*(17*k)=81*m+75 := by
    rw [show t*(17*k)=17*(t*k) by rw [←Nat.mul_assoc, Nat.mul_comm t 17,Nat.mul_assoc]]
    dsimp [m,k] at *; omega
  simpa only [wrapped,eq] using (CollatzL.collatzL_master_chain m).1 r hr

/-- The five indicated core rules are excluded when all six rules of W'' are weak. -/
theorem hybrid_core {X : Type} [Nonempty X] (d : Direction) (W : OrderData X)
    (good : Good W) (I : CollatzL.LSym → X → X) (M : Model d HybridWpp.wppRules W I)
    (r : Rule CollatzL.LSym) (hr : r∈HybridWpp.wppCoreRules) :
    ¬ ∀ x, W.lt (eval d I r.2 x) (eval d I r.1 x) := by
  have sub : ∀ r ∈ HybridWpp.wppCoreRules, r ∈ HybridWpp.wppRules := by
    intro q h; simp [HybridWpp.wppRules,h]
  let M' : Model d HybridWpp.wppCoreRules W I :=
    ⟨M.weakMono,M.strictMono,fun q h => M.weakRules q (sub q h)⟩
  apply no_unary M' good [.L,.f,.c0] [.R] .i r
  intro i t ht
  let q := i+4
  let m := t*q-3
  have prod : q≤t*q := Nat.le_mul_of_pos_left _ ht
  have hm : 1≤m := by dsimp [m,q] at *; omega
  have hn : i≤2*m := by dsimp [m,q] at *; omega
  refine ⟨2*m,q,hn,?_⟩
  have eq : 2*m+t*q=3*m+3 := by dsimp [m,q] at *; omega
  simpa only [wrapped,eq] using (HybridWpp.hybridWpp_master_chain m hm).1 r hr

#print axioms subfamily_criterion
#print axioms schaeffer_all
#print axioms hybrid_core
end UnaryBarrier

import Collatz

/-! A fixed finite hidden-state LR interpretation with infinitely many strict
odd shortcut edges to non-powers of two. It changes the Branch35 transition
at hidden state 3 into a fixed point, preserving the low branch under padding. -/
namespace HWInfiniteOddEdges
open Sym

private theorem evalLR_append {α : Type} (I : Sym → α → α) (u v : List Sym) (x : α) :
    evalLR I (u ++ v) x = evalLR I v (evalLR I u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons s us ih => exact ih (I s x)

open HWCertificate
open HW2AffineSingleton (binaryTail canonicalWord)

abbrev Point := Nat × Nat

def I : Sym → Point → Point
  | L, (x,_) => (x,0)
  | R, (x,y) => (x + min y 4,0)
  | f, (x,y) => (x, if y ≤ 3 then min (y+1) 3 else 4)
  | t, (x,y) | d2, (x,y) => (x, if y ≤ 1 then 3 else 4)
  | d0, (x,y) => (x, if y = 0 then 3 else 4)
  | d1, (x,y) => (x, if y = 0 then 2 else 4)

theorem weakMono (s : Sym) : WeakMonoHW (I s) := by
  intro ⟨x,y⟩ ⟨z,w⟩ h
  change x ≤ z ∧ y ≤ w at h
  cases s <;> simp only [I, hwLe] <;> repeat (first | split | omega)

theorem strictMono (s : Sym) : StrictMonoHW (I s) := by
  intro ⟨x,y⟩ ⟨z,w⟩ h
  change x < z ∧ y ≤ w at h
  cases s <;> simp only [I, hwLt] <;> repeat (first | split | omega)

theorem weakAll : ∀ r ∈ collatzRules, ∀ p, hwLe (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro r hr ⟨x,y⟩
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalLR, I, hwLe] <;> repeat (first | split | omega)

theorem noUniformStrictRule (r) (hr : r ∈ collatzRules) :
    ¬∀ p, hwLt (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro strictAll
  have h := (strictAll (0,4)).1
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalLR, I] at h

def source : Nat → Nat
  | 0 => 3
  | k+1 => 4 * source k + 1

def target : Nat → Nat
  | 0 => 5
  | k+1 => 4 * target k

theorem sourceOdd (k : Nat) : source k % 2 = 1 := by
  cases k with
  | zero => decide
  | succ k => unfold source; omega

theorem sourceLower (k : Nat) : k+3 ≤ source k := by
  induction k with
  | zero => decide
  | succ k ih => rw [source]; omega

private theorem targetLower (k : Nat) : 5 ≤ target k := by
  induction k with
  | zero => decide
  | succ k ih => rw [target]; omega

private theorem threeSource (k : Nat) : 3 * source k + 1 = 2 * target k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [source, target]; omega

theorem shortcutTarget (k : Nat) : HW2CanonicalSteps.step (source k) = target k := by
  simp [HW2CanonicalSteps.step, sourceOdd k, threeSource k]

theorem targetFormula (k : Nat) : target k = 5 * 4^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [target, ih, Nat.pow_succ]; ac_rfl

private theorem powerTwoResidue (j : Nat) :
    2^j % 5 = 1 ∨ 2^j % 5 = 2 ∨ 2^j % 5 = 3 ∨ 2^j % 5 = 4 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

theorem targetNotPowerOfTwo (k j : Nat) : target k ≠ 2^j := by
  intro eq
  have zero : target k % 5 = 0 := by simp [targetFormula]
  rw [eq] at zero
  rcases powerTwoResidue j with h | h | h | h <;> omega

private theorem tailMulFour (n : Nat) (hn : 1 < n) :
    binaryTail (4*n) = binaryTail n ++ [f,f] := by
  rw [binaryTail, ite_eq_left (show 1 < 4*n by omega), show 4*n/2 = 2*n by omega,
    binaryTail, ite_eq_left (show 1 < 2*n by omega), show 2*n/2 = n by omega]
  simp [show 4*n%2 = 0 by omega, show 2*n%2 = 0 by omega, List.append_assoc]

private theorem tailMulFourAddOne (n : Nat) (hn : 1 < n) :
    binaryTail (4*n+1) = binaryTail n ++ [f,t] := by
  rw [binaryTail, ite_eq_left (show 1 < 4*n+1 by omega), show (4*n+1)/2 = 2*n by omega,
    binaryTail, ite_eq_left (show 1 < 2*n by omega), show 2*n/2 = n by omega]
  simp [show (4*n+1)%2 ≠ 0 by omega, show 2*n%2 = 0 by omega, List.append_assoc]

private theorem tailOne : binaryTail 1 = [] := by
  rw [binaryTail, ite_eq_right (by decide : ¬ 1 < 1)]

private theorem tailThree : binaryTail 3 = [t] := by
  rw [binaryTail, ite_eq_left (by decide : 1 < 3)]
  change binaryTail 1 ++ [t] = [t]
  rw [tailOne] <;> rfl

private theorem tailFive : binaryTail 5 = [f,t] := by
  rw [binaryTail, ite_eq_left (by decide : 1 < 5)]
  change binaryTail 2 ++ [t] = [f,t]
  rw [binaryTail, ite_eq_left (by decide : 1 < 2)]
  change (binaryTail 1 ++ [f]) ++ [t] = [f,t]
  rw [tailOne] <;> rfl

private theorem sourceDigits (k x : Nat) :
    evalLR I (binaryTail (source k)) (x,0) = (x, if k = 0 then 3 else 4) := by
  induction k with
  | zero => rw [source, tailThree] <;> rfl
  | succ k ih =>
    have big : 1 < source k := by have h := sourceLower k; omega
    rw [source, tailMulFourAddOne (source k) big, evalLR_append, ih]
    by_cases zero : k = 0 <;> simp [zero, evalLR, I]

private theorem targetDigits (k x : Nat) : evalLR I (binaryTail (target k)) (x,0) = (x,3) := by
  induction k with
  | zero => rw [target, tailFive] <;> rfl
  | succ k ih =>
    have big : 1 < target k := by have h := targetLower k; omega
    rw [target, tailMulFour (target k) big, evalLR_append, ih] <;> rfl

/-- The sources 13, 53, 213, ... are unbounded and odd. Their respective
successors 20, 80, 320, ... are never powers of two. One fixed interpretation
strictly separates each canonical edge at every base input. -/
theorem strictInfiniteFamily (k : Nat) (p : Point) :
    hwLt (evalLR I (canonicalWord (HW2CanonicalSteps.step (source (k+1)))) p)
      (evalLR I (canonicalWord (source (k+1))) p) := by
  obtain ⟨x,y⟩ := p
  rw [shortcutTarget]
  simp only [canonicalWord, List.cons_append, evalLR, I]
  rw [evalLR_append, evalLR_append, sourceDigits, targetDigits]
  simp [evalLR, I, hwLt]

end HWInfiniteOddEdges

#print axioms HWInfiniteOddEdges.strictInfiniteFamily

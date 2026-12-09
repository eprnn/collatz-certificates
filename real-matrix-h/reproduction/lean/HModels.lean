import HPadWords

/-!
# The seven explicit models of the H paper, checked exactly

Matrices are lists of rows over `Nat` (all seven models are integer models; model 4 is written in the
conjugate form `diag(1,2)^{-1} M diag(1,2)`, see there); a word `s₁ ⋯ s_k` has matrix `M_{s₁} ⋯ M_{s_k}` (written order), the identity
for the empty word. Every claim below is a closed Boolean computation proved by `decide` (kernel evaluation, no
`native_decide`). Entries are indexed from 0; "entry (0, n-1)" is the designated top-right corner.
-/

namespace CollatzH
namespace Models
open Letter

abbrev Mat := List (List Nat)

def dot (r c : List Nat) : Nat := (List.zipWith (· * ·) r c).foldr (· + ·) 0
def col (B : Mat) (j : Nat) : List Nat := B.map fun r => r.getD j 0
def mmul (A B : Mat) : Mat := A.map fun r => (List.range (B.headD []).length).map fun j => dot r (col B j)
def ident (n : Nat) : Mat := (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0
def evalW (M : Letter → Mat) (n : Nat) (w : Word) : Mat := w.foldr (fun s acc => mmul (M s) acc) (ident n)
def entry (A : Mat) (i j : Nat) : Nat := (A.getD i []).getD j 0
/-- entrywise `A ≤ B` -/
def leE (A B : Mat) : Bool := (List.zipWith (fun ra rb => (List.zipWith (fun x y => Nat.ble x y) ra rb).all id) A B).all id
def nonnegM (_A : Mat) : Bool := true  -- entries are natural numbers
def allLetters : List Letter := [L, R, f, t, d0, d1, d2]
def nonnegModel (M : Letter → Mat) : Bool := allLetters.all fun s => nonnegM (M s)
/-- every rule of `rs` weakly oriented entrywise -/
def weakAll (M : Letter → Mat) (n : Nat) (rs : List (Word × Word)) : Bool :=
  rs.all fun p => leE (evalW M n p.2) (evalW M n p.1)
/-- the rule drops the designated entry `(i, j)` strictly -/
def strictAt (M : Letter → Mat) (n i j : Nat) (p : Word × Word) : Bool :=
  Nat.blt (entry (evalW M n p.2) i j) (entry (evalW M n p.1) i j)
/-- the rule is violated somewhere (not weakly oriented) -/
def violated (M : Letter → Mat) (n : Nat) (p : Word × Word) : Bool := !leE (evalW M n p.2) (evalW M n p.1)

def ffR : Word × Word := ([f, f, R], [d0, R])
def tttR : Word × Word := ([t, t, t, R], [d2, d2, R])
def rf0 : Word × Word := ([f, d0], [d0, f])
def rf1 : Word × Word := ([f, d1], [d0, t])
def rf2 : Word × Word := ([f, d2], [d1, f])
def rt0 : Word × Word := ([t, d0], [d1, t])
def rt1 : Word × Word := ([t, d1], [d2, f])
def rL0 : Word × Word := ([L, d0], [L, t])
def rL1 : Word × Word := ([L, d1], [L, f, f])
def rL2 : Word × Word := ([L, d2], [L, f, t])
def without (p : Word × Word) : List (Word × Word) := rulesH.filter fun q => q != p

/-! ## 1. Cone counter-model: 2 states, block diagonal -/
def M1 : Letter → Mat
  | L => [[1, 0], [0, 0]] | R => [[1, 0], [0, 0]]
  | f => [[1, 0], [0, 2]] | t => [[1, 0], [0, 2]]
  | d0 => [[1, 0], [0, 4]] | d1 => [[1, 0], [0, 4]] | d2 => [[1, 0], [0, 4]]
theorem model1_weak : nonnegModel M1 && weakAll M1 2 rulesH = true := by decide
/-- off the cones (row and column of the isolated state) the weight grows: `2^bits 4^trits` -/
theorem model1_growth : entry (evalW M1 2 [f, t, d0, d1, d2, f]) 1 1 = 2 ^ 3 * 4 ^ 3 := by decide

/-! ## 2. The outside three-state residue model (bits weight 2, trits weight 4, residues mod 3) -/
def resM (b e : Nat) (wt : Nat) : Mat :=
  (List.range 3).map fun r => (List.range 3).map fun r' => if r' = (b * r + e) % 3 then wt else 0
def M2 : Letter → Mat
  | L => [[0, 0, 0], [0, 1, 0], [0, 0, 0]] | R => [[0, 0, 0], [0, 1, 0], [0, 0, 0]]
  | f => resM 2 0 2 | t => resM 2 1 2 | d0 => resM 3 0 4 | d1 => resM 3 1 4 | d2 => resM 3 2 4
theorem model2_weak : nonnegModel M2 && weakAll M2 3 rulesH = true := by decide
/-- every pad ends in the trit 2, and `M_2 M_R = 0`: the readout of every pad is zero -/
theorem model2_pad_zero : evalW M2 3 [d2, R] = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] := by decide

/-! ## 3. Weakly monotone (not extended-monotone) control: `f(x) = x + 1`, every other letter the constant 0 (homogenized, 2 x 2) -/
def M3 : Letter → Mat
  | f => [[1, 1], [0, 1]]
  | _ => [[0, 0], [0, 1]]
theorem model3_weak : nonnegModel M3 && weakAll M3 2 rulesH = true := by decide
theorem model3_strict_unframed :
    (strictAt M3 2 0 1 rf0 && strictAt M3 2 0 1 rf1 && strictAt M3 2 0 1 rf2 && strictAt M3 2 0 1 ffR) = true := by
  decide
/-- behind `L` nothing drops: `L` maps to the constant 0 -/
theorem model3_no_drop_behind_L :
    (entry (evalW M3 2 (L :: rf0.1)) 0 1 = entry (evalW M3 2 (L :: rf0.2)) 0 1 ∧
     entry (evalW M3 2 (L :: ffR.1)) 0 1 = entry (evalW M3 2 (L :: ffR.2)) 0 1) := by decide

/-! ## 4. Without `L1`, `L2`: the paper's model has bits `I + E12`, trits `I + (3/2) E12`, `M_L = M_R = I`.
Conjugating by `D = diag(1, 2)` (`A ↦ D⁻¹ A D` multiplies entry `(0,1)` by 2 and keeps all others) preserves every
product and every entrywise comparison; the conjugate below has bits `I + 2 E12`, trits `I + 3 E12`, and its drop of
entry `(0,1)` is exactly 1, i.e. exactly `1/2` in the paper's normalisation. -/
def M4 : Letter → Mat
  | L => [[1, 0], [0, 1]] | R => [[1, 0], [0, 1]]
  | f => [[1, 2], [0, 1]] | t => [[1, 2], [0, 1]]
  | _ => [[1, 3], [0, 1]]
theorem model4_nine : nonnegModel M4 && weakAll M4 2 ((without rL1).filter fun q => q != rL2) = true := by decide
theorem model4_ffR_drop : entry (evalW M4 2 ffR.1) 0 1 = entry (evalW M4 2 ffR.2) 0 1 + 1 := by decide
theorem model4_L12_violated : (violated M4 2 rL1 && violated M4 2 rL2) = true := by decide

/-! ## 5-7. Additive single-deletion models `I + w_s E12`, `M_L = M_R = I` -/
def addM (wf wt w0 w1 w2 : Nat) : Letter → Mat
  | L => [[1, 0], [0, 1]] | R => [[1, 0], [0, 1]]
  | f => [[1, wf], [0, 1]] | t => [[1, wt], [0, 1]]
  | d0 => [[1, w0], [0, 1]] | d1 => [[1, w1], [0, 1]] | d2 => [[1, w2], [0, 1]]
def M5 := addM 1 1 2 2 2
def M6 := addM 1 2 2 2 3
def M7 := addM 1 2 2 3 3
theorem model5 : (nonnegModel M5 && weakAll M5 2 (without tttR) && violated M5 2 tttR && strictAt M5 2 0 1 rL0) = true := by
  decide
theorem model6 : (nonnegModel M6 && weakAll M6 2 (without rf1) && violated M6 2 rf1 && strictAt M6 2 0 1 rf2) = true := by
  decide
theorem model7 : (nonnegModel M7 && weakAll M7 2 (without rt0) && violated M7 2 rt0 && strictAt M7 2 0 1 rt1 &&
    strictAt M7 2 0 1 rL1) = true := by
  decide

end Models
end CollatzH

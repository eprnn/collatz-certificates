import Std

namespace PolyFaces

abbrev Vec (d : Nat) := Fin d → Nat
abbrev Face (d : Nat) := Fin d → Prop

def OnFace {d : Nat} (S : Face d) (x : Vec d) : Prop :=
  ∀ i, 0 < x i ↔ S i

inductive Poly (d : Nat) where
  | const (n : Nat)
  | var (i : Fin d)
  | add (p q : Poly d)
  | mul (p q : Poly d)

def Poly.eval {d : Nat} : Poly d → Vec d → Nat
  | .const n, _ => n
  | .var i, x => x i
  | .add p q, x => p.eval x + q.eval x
  | .mul p q, x => p.eval x * q.eval x

abbrev PMap (d : Nat) := Fin d → Poly d

def applyMap {d : Nat} (F : PMap d) (x : Vec d) : Vec d :=
  fun i => (F i).eval x

def Poly.subst {d : Nat} (p : Poly d) (F : PMap d) : Poly d :=
  match p with
  | .const n => .const n
  | .var i => F i
  | .add p q => .add (p.subst F) (q.subst F)
  | .mul p q => .mul (p.subst F) (q.subst F)

@[simp] theorem eval_subst {d : Nat} (p : Poly d) (F : PMap d) (x : Vec d) :
    (p.subst F).eval x = p.eval (applyMap F x) := by
  induction p <;> simp_all [Poly.subst, Poly.eval, applyMap]

def iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iter f n x)

def iterMap {d : Nat} (F : PMap d) : Nat → PMap d
  | 0 => fun i => .var i
  | n+1 => fun i => (F i).subst (iterMap F n)

theorem eval_iterMap {d : Nat} (F : PMap d) (n : Nat) (x : Vec d) :
    applyMap (iterMap F n) x = iter (applyMap F) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    change ((F i).subst (iterMap F n)).eval x =
      (F i).eval (iter (applyMap F) n x)
    rw [eval_subst, ih]

private theorem product_pos (a b : Nat) : 0 < a*b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,
   fun ⟨ha, hb⟩ => Nat.mul_pos ha hb⟩

theorem eval_pos_iff {d : Nat} (p : Poly d) {S : Face d} {x y : Vec d}
    (hx : OnFace S x) (hy : OnFace S y) :
    0 < p.eval x ↔ 0 < p.eval y := by
  induction p with
  | const n => rfl
  | var i => exact (hx i).trans (hy i).symm
  | add p q hp hq =>
    simp only [Poly.eval, Nat.add_pos_iff_pos_or_pos, hp, hq]
  | mul p q hp hq =>
    simp only [Poly.eval, product_pos, hp, hq]

theorem eval_mono {d : Nat} (p : Poly d) {x y : Vec d} (h : ∀ i, x i ≤ y i) :
    p.eval x ≤ p.eval y := by
  induction p with
  | const n => exact Nat.le_refl n
  | var i => exact h i
  | add p q hp hq => exact Nat.add_le_add hp hq
  | mul p q hp hq => exact Nat.mul_le_mul hp hq

/-- Every decrease comes from some decreasing input whose value the polynomial
dominates everywhere on the given support face. -/
theorem drop_witness {d : Nat} (p : Poly d) {S : Face d} {x y : Vec d}
    (hx : OnFace S x) (_hy : OnFace S y) (hlt : p.eval y < p.eval x) :
    ∃ i, y i < x i ∧ ∀ z, OnFace S z → z i ≤ p.eval z := by
  induction p with
  | const n => exact False.elim ((Nat.lt_irrefl n) hlt)
  | var i => exact ⟨i, hlt, fun _ _ => Nat.le_refl _⟩
  | add p q hp hq =>
    change p.eval y + q.eval y < p.eval x + q.eval x at hlt
    by_cases h : p.eval y < p.eval x
    · obtain ⟨i, hi, hdom⟩ := hp h
      exact ⟨i, hi, fun z hz => Nat.le_trans (hdom z hz) (Nat.le_add_right _ _)⟩
    · have hq' : q.eval y < q.eval x := by omega
      obtain ⟨i, hi, hdom⟩ := hq hq'
      exact ⟨i, hi, fun z hz => Nat.le_trans (hdom z hz) (Nat.le_add_left _ _)⟩
  | mul p q hp hq =>
    change p.eval y * q.eval y < p.eval x * q.eval x at hlt
    have hpos : 0 < p.eval x * q.eval x := Nat.zero_lt_of_lt hlt
    obtain ⟨hpx, hqx⟩ := (product_pos _ _).mp hpos
    by_cases h : p.eval y < p.eval x
    · obtain ⟨i, hi, hdom⟩ := hp h
      exact ⟨i, hi, fun z hz => Nat.le_trans (hdom z hz)
        (Nat.le_mul_of_pos_right _ ((eval_pos_iff q hx hz).mp hqx))⟩
    · have hq' : q.eval y < q.eval x := by
        apply Nat.lt_of_not_ge
        intro hqle
        exact (Nat.not_le_of_lt hlt) (Nat.mul_le_mul (Nat.le_of_not_gt h) hqle)
      obtain ⟨i, hi, hdom⟩ := hq hq'
      exact ⟨i, hi, fun z hz => Nat.le_trans (hdom z hz)
        (Nat.le_mul_of_pos_left _ ((eval_pos_iff p hx hz).mp hpx))⟩

def Dominates {d : Nat} (S : Face d) (F : PMap d) (i j : Fin d) : Prop :=
  ∀ z, OnFace S z → z i ≤ applyMap F z j

theorem face_dependency {d : Nat} {S : Face d} (F : PMap d) {x y : Vec d}
    (hx : OnFace S x) (hy : OnFace S y) (j : Fin d)
    (h : ∀ i, Dominates S F i j → x i ≤ y i) : applyMap F x j ≤ applyMap F y j := by
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨i, hi, hd⟩ := drop_witness (F j) hx hy hlt
  exact (Nat.not_le_of_lt hi) (h i hd)

end PolyFaces

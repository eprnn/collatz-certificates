/-! Rigidity of nonnegative, monotone additive digit costs.
All five indexed rule inequalities are required only on strictly positive inputs.
Both boundary tests are single instances at one. -/
namespace PositiveDigitCosts

structure Laws (F T A B C : Nat → Nat) : Prop where
  monoF : ∀ a b, a ≤ b → F a ≤ F b
  monoT : ∀ a b, a ≤ b → T a ≤ T b
  monoA : ∀ a b, a ≤ b → A a ≤ A b
  monoB : ∀ a b, a ≤ b → B a ≤ B b
  monoC : ∀ a b, a ≤ b → C a ≤ C b
  tR : ∀ y, 0 < y → C y ≤ T y
  f2 : ∀ y, 0 < y → B y + F (3*y+1) ≤ F y + C (2*y)
  f1 : ∀ y, 0 < y → A y + T (3*y) ≤ F y + B (2*y)
  t0 : ∀ y, 0 < y → B y + T (3*y+1) ≤ T y + A (2*y+1)
  t2 : ∀ y, 0 < y → C y + T (3*y+2) ≤ T y + C (2*y+1)
  left0 : T 1 ≤ A 1
  left2 : F 1 + T 2 ≤ C 1

variable {F T A B C : Nat → Nat}

private theorem base (H : Laws F T A B C) : F 1 = 0 ∧ T 3 = 0 := by
  have tr1 := H.tR 1 (by decide)
  have tr2 := H.tR 2 (by decide)
  have tr3 := H.tR 3 (by decide)
  have t12 := H.monoT 1 2 (by decide)
  have c12 := H.monoC 1 2 (by decide)
  have left := H.left2
  have f1 : F 1 = 0 := by omega
  have c1 : C 1 = T 1 := by omega
  have c2 : C 2 = T 2 := by omega
  have step (y : Nat) (positive : 0 < y) (fixed : C y = T y) :
      T (3*y+2) ≤ C (2*y+1) := by
    have h := H.t2 y positive
    omega
  have t5 : T 5 ≤ C 3 := step 1 (by decide) c1
  have t8 : T 8 ≤ C 5 := step 2 (by decide) c2
  have c3 : C 3 = T 3 := by
    have h := H.monoT 3 5 (by decide)
    omega
  have c4 : C 4 = T 4 := by
    have h := H.monoC 3 4 (by decide)
    have k := H.monoT 4 5 (by decide)
    have m := H.tR 4 (by decide)
    omega
  have t11 : T 11 ≤ C 7 := step 3 (by decide) c3
  have t14 : T 14 ≤ C 9 := step 4 (by decide) c4
  have top : T 14 ≤ T 3 := calc
    T 14 ≤ C 9 := t14
    _ ≤ T 9 := H.tR 9 (by decide)
    _ ≤ T 11 := H.monoT 9 11 (by decide)
    _ ≤ C 7 := t11
    _ ≤ T 7 := H.tR 7 (by decide)
    _ ≤ T 8 := H.monoT 7 8 (by decide)
    _ ≤ C 5 := t8
    _ ≤ T 5 := H.tR 5 (by decide)
    _ ≤ C 3 := t5
    _ ≤ T 3 := tr3
  have flat (j : Nat) (lo : 3 ≤ j) (hi : j ≤ 14) : T j = T 3 ∧ C j = T 3 := by
    have a := H.monoT 3 j lo
    have b := H.monoT j 14 hi
    have c := H.monoC 3 j lo
    have d := H.tR j (by omega)
    constructor <;> omega
  have b2 : B 2 ≤ T 3 := by
    have a : B 2 + F 7 ≤ F 2 + C 4 := H.f2 2 (by decide)
    have b := H.monoF 2 7 (by decide)
    have c := (flat 4 (by decide) (by decide)).2
    omega
  have a1 : A 1 + T 3 ≤ F 1 + B 2 := H.f1 1 (by decide)
  have l0 := H.left0
  have tz1 : T 1 = 0 := by omega
  have wz : B 1 + F 4 ≤ F 1 + C 2 := H.f2 1 (by decide)
  have f3 : F 3 = 0 := by
    have h := H.monoF 3 4 (by decide)
    omega
  have b6 : B 6 ≤ T 3 := by
    have a : B 6 + F 19 ≤ F 6 + C 12 := H.f2 6 (by decide)
    have b := H.monoF 6 19 (by decide)
    have c := (flat 12 (by decide) (by decide)).2
    omega
  have a3 : A 3 + T 9 ≤ F 3 + B 6 := H.f1 3 (by decide)
  have t9 := (flat 9 (by decide) (by decide)).1
  have t4 := (flat 4 (by decide) (by decide)).1
  have last : B 1 + T 4 ≤ T 1 + A 3 := H.t0 1 (by decide)
  exact ⟨f1, by omega⟩

theorem all_zero (H : Laws F T A B C) (n : Nat) :
    F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0 := by
  obtain ⟨f1, t3⟩ := base H
  have TZ (k : Nat) : T k = 0 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases small : k ≤ 3
      · have h := H.monoT k 3 small
        omega
      let y := (k-2)/2
      have pos : 0 < y := by dsimp [y]; omega
      have sub : 2*y+1 < k := by dsimp [y]; omega
      have bound : k ≤ 3*y+2 := by dsimp [y]; omega
      have a := ih y (by omega)
      have b := ih (2*y+1) sub
      have c := H.tR (2*y+1) (by omega)
      have d := H.t2 y pos
      have e := H.monoT k (3*y+2) bound
      omega
  have CZ (k : Nat) : C k = 0 := by
    have a := H.tR (k+1) (by omega)
    have b := TZ (k+1)
    have c := H.monoC k (k+1) (by omega)
    omega
  have boundF (k : Nat) (positive : 0 < k) : F (3*k+1) ≤ F k := by
    have a := H.f2 k positive
    have b := CZ (2*k)
    omega
  have FZ (k : Nat) : F k = 0 := by
    induction k with
    | zero =>
      have a := H.monoF 0 1 (by decide)
      omega
    | succ k ih =>
      cases k with
      | zero => exact f1
      | succ k =>
        change F (k+1) = 0 at ih
        change F (k+2) = 0
        have a := boundF (k+1) (by omega)
        have b := H.monoF (k+2) (3*(k+1)+1) (by omega)
        omega
  have BZ (k : Nat) : B k = 0 := by
    have a := H.f2 (k+1) (by omega)
    have b := FZ (k+1)
    have c := CZ (2*(k+1))
    have d := H.monoB k (k+1) (by omega)
    omega
  have AZ (k : Nat) : A k = 0 := by
    have a := H.f1 (k+1) (by omega)
    have b := FZ (k+1)
    have c := BZ (2*(k+1))
    have d := H.monoA k (k+1) (by omega)
    omega
  exact ⟨FZ n, TZ n, AZ n, BZ n, CZ n⟩

#print axioms all_zero
end PositiveDigitCosts

namespace HWShiftCosts

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq

open Sym
abbrev Point := Nat × Nat
abbrev Cost := Sym → Nat → Nat

def rules : List (List Sym × List Sym) :=
  [([f,R],[R]), ([t,R],[d2,R]), ([f,d0],[d0,f]), ([f,d1],[d0,t]),
   ([f,d2],[d1,f]), ([t,d0],[d1,t]), ([t,d1],[d2,f]), ([t,d2],[d2,t]),
   ([L,d0],[L,t]), ([L,d1],[L,f,f]), ([L,d2],[L,f,t])]

def weak (p q : Point) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2
def digit : Sym → Prop | L | R => False | _ => True

def state : Sym → Nat → Nat
  | f, y => 2*y
  | t, y => 2*y+1
  | d0, y => 3*y
  | d1, y => 3*y+1
  | d2, y => 3*y+2
  | _, _ => 0

def down (shift : Bool) (n : Nat) : Nat := if shift then n - 1 else n

def next (shift : Bool) (s : Sym) (y : Nat) : Nat :=
  if shift then state s (y+1) - 1 else state s y

def interp (shift : Bool) (W : Cost) (ell phi : Nat → Nat) : Sym → Point → Point
  | L, (x,y) => (x + ell y, down shift 1)
  | R, (x,y) => (x + phi y, 0)
  | s, (x,y) => (x + W s y, next shift s y)

def eval (shift : Bool) (W : Cost) (ell phi : Nat → Nat) : List Sym → Point → Point
  | [], p => p
  | s :: w, p => eval shift W ell phi w (interp shift W ell phi s p)

abbrev WeakMono (shift : Bool) (W : Cost) (ell phi : Nat → Nat) :=
  ∀ s p q, weak p q → weak (interp shift W ell phi s p) (interp shift W ell phi s q)

abbrev AllWeak (shift : Bool) (W : Cost) (ell phi : Nat → Nat) :=
  ∀ r ∈ rules, ∀ p, weak (eval shift W ell phi r.2 p) (eval shift W ell phi r.1 p)

def lift (shift : Bool) (W : Cost) (s : Sym) (n : Nat) : Nat := W s (down shift n)

private theorem down_mono (shift : Bool) {n m : Nat} (h : n ≤ m) :
    down shift n ≤ down shift m := by
  cases shift <;> simp [down] <;> omega

private theorem lift_mono {shift W ell phi} (M : WeakMono shift W ell phi)
    (s : Sym) (hs : digit s) (a b : Nat) (hab : a ≤ b) :
    lift shift W s a ≤ lift shift W s b := by
  have h := (M s (0, down shift a) (0, down shift b) ⟨Nat.le_refl 0, down_mono shift hab⟩).1
  cases s <;> first | contradiction | simpa [interp, lift] using h

private theorem phi_mono {shift W ell phi} (M : WeakMono shift W ell phi)
    (a b : Nat) (hab : a ≤ b) : phi a ≤ phi b := by
  simpa [interp] using (M R (0,a) (0,b) ⟨Nat.le_refl 0,hab⟩).1

private theorem ell_mono {shift W ell phi} (M : WeakMono shift W ell phi)
    (a b : Nat) (hab : a ≤ b) : ell a ≤ ell b := by
  simpa [interp] using (M L (0,a) (0,b) ⟨Nat.le_refl 0,hab⟩).1

private theorem digit_interpretation (shift : Bool) (W : Cost) (ell phi : Nat → Nat)
    (s : Sym) (hs : digit s) (n x : Nat) (hn : 0 < n) :
    interp shift W ell phi s (x, down shift n) =
      (x + lift shift W s n, down shift (state s n)) := by
  have he : n - 1 + 1 = n := by omega
  cases s <;> try contradiction
  all_goals cases shift <;> simp only [interp, next, lift, down, Bool.false_eq_true, ite_false,
    ite_true, he]

private theorem laws_of_weak {shift W ell phi}
    (M : WeakMono shift W ell phi) (H : AllWeak shift W ell phi) :
    PositiveDigitCosts.Laws (lift shift W f) (lift shift W t)
      (lift shift W d0) (lift shift W d1) (lift shift W d2) := by
  have vf := digit_interpretation shift W ell phi f trivial
  have vt := digit_interpretation shift W ell phi t trivial
  have va := digit_interpretation shift W ell phi d0 trivial
  have vb := digit_interpretation shift W ell phi d1 trivial
  have vc := digit_interpretation shift W ell phi d2 trivial
  refine ⟨lift_mono M f trivial, lift_mono M t trivial, lift_mono M d0 trivial,
    lift_mono M d1 trivial, lift_mono M d2 trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h := (H ([t,R],[d2,R]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vc y _ hy, interp.eq_2, state, Nat.zero_add] at h
    have hp := phi_mono M _ _ (down_mono shift (show 2*y+1 ≤ 3*y+2 by omega))
    omega
  · intro y hy
    have h := (H ([f,d2],[d1,f]) (by decide) (0, down shift y)).1
    simp only [eval, vf y _ hy, vb y _ hy, state,
      vf (3*y+1) _ (by omega), vc (2*y) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([f,d1],[d0,t]) (by decide) (0, down shift y)).1
    simp only [eval, vf y _ hy, va y _ hy, state,
      vt (3*y) _ (by omega), vb (2*y) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([t,d0],[d1,t]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vb y _ hy, state,
      vt (3*y+1) _ (by omega), va (2*y+1) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([t,d2],[d2,t]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vc y _ hy, state,
      vt (3*y+2) _ (by omega), vc (2*y+1) _ (by omega), Nat.zero_add] at h
    exact h
  · have h := (H ([L,d0],[L,t]) (by decide) (0,0)).1
    simp only [eval, interp.eq_1, vt 1 _ (by decide), va 1 _ (by decide), Nat.zero_add] at h
    omega
  · have h := (H ([L,d2],[L,f,t]) (by decide) (0,0)).1
    simp only [eval, interp.eq_1, vf 1 _ (by decide), vc 1 _ (by decide), state,
      vt 2 _ (by decide), Nat.zero_add] at h
    omega

/-- All five additive digit costs vanish, including at the shifted origin. -/
theorem digit_costs_zero {shift W ell phi} (M : WeakMono shift W ell phi)
    (H : AllWeak shift W ell phi) (s : Sym) (hs : digit s) (y : Nat) : W s y = 0 := by
  let n := if shift then y + 1 else y
  have hd : down shift n = y := by cases shift <;> simp [n, down]
  obtain ⟨hf, ht, ha, hb, hc⟩ := PositiveDigitCosts.all_zero (laws_of_weak M H) n
  cases s <;> first | contradiction | simpa [lift, hd] using hf | simpa [lift, hd] using ht |
    simpa [lift, hd] using ha | simpa [lift, hd] using hb | simpa [lift, hd] using hc

private theorem tR_condition {shift W ell phi} (H : AllWeak shift W ell phi)
    (Z : ∀ s, digit s → ∀ y, W s y = 0) (y : Nat) :
    phi (next shift d2 y) ≤ phi (next shift t y) := by
  have h := (H ([t,R],[d2,R]) (by decide) (0,y)).1
  simpa only [eval, interp, Z t trivial, Z d2 trivial, Nat.add_zero, Nat.zero_add] using h

/-- After a positive virtual input, both models force the same plateau.
    The original model additionally tests the unshifted input zero. -/
def ReadoutShape (shift : Bool) (phi : Nat → Nat) : Prop :=
  (∀ n, 3 ≤ n → phi (down shift n) = phi (down shift 3)) ∧
  (shift = false → phi 2 = phi 1)

private theorem virtual_plateau (g : Nat → Nat)
    (M : ∀ a b, a ≤ b → g a ≤ g b)
    (H : ∀ y, 0 < y → g (3*y+2) ≤ g (2*y+1))
    (n : Nat) (hn : 3 ≤ n) : g n = g 3 := by
  by_cases he : n = 3
  · rw [he]
  · let y := (n - 2) / 2
    have hy : 0 < y := by dsimp [y]; omega
    have hlow := M 3 n hn
    have hhigh := M n (3*y+2) (by dsimp [y]; omega)
    have hsmall := virtual_plateau g M H (2*y+1) (by omega)
    have hmid := H y hy
    omega
termination_by n
decreasing_by omega

private theorem readout_shape {shift phi} (M : ∀ a b, a ≤ b → phi a ≤ phi b)
    (H : ∀ y, phi (next shift d2 y) ≤ phi (next shift t y)) :
    ReadoutShape shift phi := by
  have hp (y : Nat) (hy : 0 < y) :
      phi (down shift (3*y+2)) ≤ phi (down shift (2*y+1)) := by
    have h := H (down shift y)
    have he : y - 1 + 1 = y := by omega
    cases shift <;> simpa [next, state, down, he] using h
  have hmono (a b : Nat) (h : a ≤ b) := M _ _ (down_mono shift h)
  refine ⟨virtual_plateau (fun n => phi (down shift n)) hmono hp, ?_⟩
  intro h
  subst shift
  have hh := H 0
  have hh' : phi 2 ≤ phi 1 := hh
  exact Nat.le_antisymm hh' (M 1 2 (by decide))

private theorem tR_of_readout_shape {shift phi} (S : ReadoutShape shift phi) (y : Nat) :
    phi (next shift d2 y) ≤ phi (next shift t y) := by
  cases shift
  · by_cases hy : y = 0
    · subst y
      change phi 2 ≤ phi 1
      rw [S.2 rfl]
      exact Nat.le_refl _
    · have h1 := S.1 (3*y+2) (by omega)
      have h2 := S.1 (2*y+1) (by omega)
      simp only [down, Bool.false_eq_true, ite_false] at h1 h2
      change phi (3*y+2) ≤ phi (2*y+1)
      rw [h1,h2]
      exact Nat.le_refl _
  · have h1 := S.1 (3*(y+1)+2) (by omega)
    have h2 := S.1 (2*(y+1)+1) (by omega)
    change phi (down true (3*(y+1)+2)) ≤ phi (down true (2*(y+1)+1))
    rw [h1,h2]
    exact Nat.le_refl _

/-- Classification of all additive interpretations of either exact alphabet. -/
theorem admissible_iff (shift : Bool) (W : Cost) (ell phi : Nat → Nat) :
    (WeakMono shift W ell phi ∧ AllWeak shift W ell phi) ↔
      (∀ s, digit s → ∀ y, W s y = 0) ∧
      (∀ a b, a ≤ b → ell a ≤ ell b) ∧
      (∀ a b, a ≤ b → phi a ≤ phi b) ∧ ReadoutShape shift phi := by
  constructor
  · rintro ⟨M,H⟩
    have Z := digit_costs_zero M H
    exact ⟨Z, ell_mono M, phi_mono M, readout_shape (phi_mono M) (tR_condition H Z)⟩
  · rintro ⟨Z, ML, MR, S⟩
    constructor
    · intro s ⟨a,y⟩ ⟨b,z⟩ h
      have hx : a ≤ b := h.1
      have hy : y ≤ z := h.2
      cases s
      case L => exact ⟨Nat.add_le_add hx (ML _ _ hy), Nat.le_refl _⟩
      case R => exact ⟨Nat.add_le_add hx (MR _ _ hy), Nat.le_refl _⟩
      all_goals
        cases shift <;>
          simp only [weak, interp, next, state, Z f trivial, Z t trivial,
            Z d0 trivial, Z d1 trivial, Z d2 trivial, Nat.add_zero,
            Bool.false_eq_true, ite_false, ite_true] <;> omega
    · intro r hr ⟨x,y⟩
      have hfr : phi y ≤ phi (next shift f y) :=
        MR _ _ (by cases shift <;> simp [next, state] <;> omega)
      have htr := tR_of_readout_shape S y
      simp [rules] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [eval, interp, Z f trivial, Nat.add_zero, weak] using
          (show x + phi y ≤ x + phi (next shift f y) ∧ 0 ≤ 0 from
            ⟨Nat.add_le_add_left hfr x, Nat.le_refl _⟩)
      · simpa only [eval, interp, Z t trivial, Z d2 trivial, Nat.add_zero, weak] using
          (show x + phi (next shift d2 y) ≤ x + phi (next shift t y) ∧ 0 ≤ 0 from
            ⟨Nat.add_le_add_left htr x, Nat.le_refl _⟩)
      all_goals
        cases shift <;>
          simp only [weak, eval, interp, next, state, down, Z f trivial, Z t trivial,
            Z d0 trivial, Z d1 trivial, Z d2 trivial, Nat.add_zero,
            Bool.false_eq_true, ite_false, ite_true] <;> omega

end HWShiftCosts

/-! Six actual unshifted LR rules force all five monotone additive digit gains
to vanish. In the proof only f1 and t0 need their instances at hidden input zero. -/
namespace PositiveDigitCosts

structure SixLaws (F T A B C : Nat → Nat) : Prop where
  monoF : ∀ a b, a ≤ b → F a ≤ F b
  monoT : ∀ a b, a ≤ b → T a ≤ T b
  monoA : ∀ a b, a ≤ b → A a ≤ A b
  monoB : ∀ a b, a ≤ b → B a ≤ B b
  monoC : ∀ a b, a ≤ b → C a ≤ C b
  tR : ∀ y, 0 < y → C y ≤ T y
  f2 : ∀ y, 0 < y → B y + F (3*y+1) ≤ F y + C (2*y)
  f1 : ∀ y, A y + T (3*y) ≤ F y + B (2*y)
  t0 : ∀ y, B y + T (3*y+1) ≤ T y + A (2*y+1)
  t2 : ∀ y, 0 < y → C y + T (3*y+2) ≤ T y + C (2*y+1)
  left2 : F 1 + T 2 ≤ C 1

theorem SixLaws.toPositive {F T A B C} (H : SixLaws F T A B C) : Laws F T A B C := by
  refine ⟨H.monoF, H.monoT, H.monoA, H.monoB, H.monoC, H.tR, H.f2,
          fun y _ => H.f1 y, fun y _ => H.t0 y, H.t2, ?_, H.left2⟩
  have c1 := H.tR 1 (by decide)
  have t12 := H.monoT 1 2 (by decide)
  have l2 := H.left2
  have f01 := H.monoF 0 1 (by decide)
  have f1zero : A 0 + T 0 ≤ F 0 + B 0 := H.f1 0
  have t0zero : B 0 + T 1 ≤ T 0 + A 1 := H.t0 0
  omega

theorem six_all_zero {F T A B C} (H : SixLaws F T A B C) (y : Nat) :
    F y = 0 ∧ T y = 0 ∧ A y = 0 ∧ B y = 0 ∧ C y = 0 :=
  all_zero H.toPositive y

end PositiveDigitCosts

namespace HWShiftCosts
open Sym

def originalSix : List (List Sym × List Sym) :=
  [([t,R],[d2,R]), ([f,d2],[d1,f]), ([f,d1],[d0,t]),
   ([t,d0],[d1,t]), ([t,d2],[d2,t]), ([L,d2],[L,f,t])]

theorem originalSix_subset : originalSix.length = 6 ∧ originalSix.Nodup ∧ originalSix ⊆ rules :=
  ⟨rfl, by decide, by decide⟩

abbrev OriginalSixWeak (W : Cost) (ell phi : Nat → Nat) :=
  ∀ r ∈ originalSix, ∀ p, weak (eval false W ell phi r.2 p) (eval false W ell phi r.1 p)

theorem originalSix_cost_laws {W ell phi} (M : WeakMono false W ell phi) (H : OriginalSixWeak W ell phi) :
    PositiveDigitCosts.SixLaws (W f) (W t) (W d0) (W d1) (W d2) := by
  have m (s : Sym) (hd : digit s) (a b : Nat) (hab : a ≤ b) : W s a ≤ W s b := by
    have h := (M s (0,a) (0,b) ⟨Nat.le_refl 0,hab⟩).1
    cases s <;> first | contradiction | simpa [interp] using h
  refine ⟨m f trivial, m t trivial, m d0 trivial, m d1 trivial, m d2 trivial,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    have rule := (H ([t,R],[d2,R]) (by decide) (0,y)).1
    have ph : phi (2*y+1) ≤ phi (3*y+2) := by
      have h := (M R (0,2*y+1) (0,3*y+2) ⟨Nat.le_refl 0,by omega⟩).1
      simpa [interp] using h
    simp [eval, interp, next, state] at rule
    omega
  · intro y _
    simpa [eval, interp, next, state] using (H ([f,d2],[d1,f]) (by decide) (0,y)).1
  · intro y
    simpa [eval, interp, next, state] using (H ([f,d1],[d0,t]) (by decide) (0,y)).1
  · intro y
    simpa [eval, interp, next, state] using (H ([t,d0],[d1,t]) (by decide) (0,y)).1
  · intro y _
    simpa [eval, interp, next, state] using (H ([t,d2],[d2,t]) (by decide) (0,y)).1
  · have rule := (H ([L,d2],[L,f,t]) (by decide) (0,0)).1
    simp [eval, interp, down, next, state] at rule
    omega

theorem originalSix_digit_costs_zero {W ell phi} (M : WeakMono false W ell phi)
    (H : OriginalSixWeak W ell phi) (s : Sym) (hd : digit s) (y : Nat) : W s y = 0 := by
  obtain ⟨hf,ht,ha,hb,hc⟩ := PositiveDigitCosts.six_all_zero (originalSix_cost_laws M H) y
  cases s <;> first | contradiction | assumption

#print axioms originalSix_digit_costs_zero
end HWShiftCosts

namespace HWOriginalLower
open HWShiftCosts
open HWShiftCosts.Sym
abbrev PairRule := List Sym × List Sym

def tenMinus (i : Nat) (r : PairRule) : Bool :=
  if i = 0 then r != ([t,R],[d2,R]) else
  if i = 1 then r != ([f,d1],[d0,t]) else
  if i = 2 then r != ([f,d2],[d1,f]) else
  if i = 3 then r != ([t,d0],[d1,t]) else
  if i = 4 then r != ([t,d2],[d2,t]) else
  r != ([L,d1],[L,f,f]) && r != ([L,d2],[L,f,t])

def permitted (i : Nat) := rules.filter (tenMinus i)

def ridge (y : Nat) := (y-2)*(y-2)
def counter : Nat → Cost
  | 0 => fun s _ => match s with | f | t => 1 | d0 | d1 | d2 => 2 | _ => 0
  | 1 => fun s _ => match s with | d0 => 1 | _ => 0
  | 2 => fun s _ => match s with | d0 | d1 => 1 | _ => 0
  | 3 => fun s y => match s with | t | d2 => if 3 ≤ y then 1 else 0
                                 | d1 => if 2 ≤ y then 1 else 0 | _ => 0
  | 4 => fun s y => match s with | t | d2 => ridge y | d0 | d1 => ridge (2*y) | _ => 0
  | _ => fun s _ => match s with | L | R => 0 | _ => 1

abbrev zeroCost := fun (_ : Nat) => 0
abbrev oriented (i : Nat) (r : PairRule) := ∀ p,
  weak (eval false (counter i) zeroCost zeroCost r.2 p)
       (eval false (counter i) zeroCost zeroCost r.1 p)

private theorem monoridge {y z : Nat} (h : y ≤ z) : ridge y ≤ ridge z :=
  Nat.mul_le_mul (Nat.sub_le_sub_right h 2) (Nat.sub_le_sub_right h 2)

private theorem allMono (i : Nat) (hb : i < 6) : WeakMono false (counter i) zeroCost zeroCost := by
  intro s ⟨x,y⟩ ⟨u,v⟩ h
  have hv := h.2
  have hx := h.1
  change y ≤ v at hv
  change x ≤ u at hx
  have ry := monoridge hv
  have rz := monoridge (Nat.mul_le_mul_left 2 hv)
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hc with h|h|h|h|h|h <;> subst i <;> cases s <;>
    simp [interp, weak, HWShiftCosts.next, state, down, counter, zeroCost] <;> (repeat first | split) <;> omega

private theorem valid0 (r : PairRule) (hr : r ∈ permitted 0) : oriented 0 r := by
  have exactList : permitted 0 = [([f, R], [R]), ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]), ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]), ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])] := by decide
  rw [exactList] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  intro ⟨x,y⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eval, interp, HWShiftCosts.next, state, weak, down, counter, zeroCost] <;> (repeat first | split) <;> omega

private theorem valid1 (r : PairRule) (hr : r ∈ permitted 1) : oriented 1 r := by
  have exactList : permitted 1 = [([f, R], [R]), ([t, R], [d2, R]), ([f, d0], [d0, f]), ([f, d2], [d1, f]), ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]), ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])] := by decide
  rw [exactList] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  intro ⟨x,y⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eval, interp, HWShiftCosts.next, state, weak, down, counter, zeroCost] <;> (repeat first | split) <;> omega

private theorem valid2 (r : PairRule) (hr : r ∈ permitted 2) : oriented 2 r := by
  have exactList : permitted 2 = [([f, R], [R]), ([t, R], [d2, R]), ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]), ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])] := by decide
  rw [exactList] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  intro ⟨x,y⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eval, interp, HWShiftCosts.next, state, weak, down, counter, zeroCost] <;> (repeat first | split) <;> omega

private theorem valid3 (r : PairRule) (hr : r ∈ permitted 3) : oriented 3 r := by
  have exactList : permitted 3 = [([f, R], [R]), ([t, R], [d2, R]), ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]), ([t, d1], [d2, f]), ([t, d2], [d2, t]), ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])] := by decide
  rw [exactList] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  intro ⟨x,y⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eval, interp, HWShiftCosts.next, state, weak, down, counter, zeroCost] <;> (repeat first | split) <;> omega

private theorem valid4 (r : PairRule) (hr : r ∈ permitted 4) : oriented 4 r := by
  have exactList : permitted 4 = [([f, R], [R]), ([t, R], [d2, R]), ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]), ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])] := by decide
  rw [exactList] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  intro ⟨x,y⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases y with _ | _ | _ | y
  all_goals simp [eval, interp, HWShiftCosts.next, state, weak, down, counter, zeroCost, ridge, Nat.mul_succ, Nat.succ_mul, Nat.add_mul, Nat.mul_add] <;> omega

private theorem valid5 (r : PairRule) (hr : r ∈ permitted 5) : oriented 5 r := by
  have exactList : permitted 5 = [([f, R], [R]), ([t, R], [d2, R]), ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]), ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]), ([L, d0], [L, t])] := by decide
  rw [exactList] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  intro ⟨x,y⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eval, interp, HWShiftCosts.next, state, weak, down, counter, zeroCost] <;> (repeat first | split) <;> omega

end HWOriginalLower

namespace HWOriginalLower
open HWShiftCosts
open HWShiftCosts.Sym

private def witnessIndices : List Nat := [0, 1, 2, 3, 4, 5]

/-- Every rule excludes at most one witness. Tag six excludes none. -/
private def badLabel (r : PairRule) : Nat :=
  match rules.idxOf r with
  | 1 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 7 => 4
  | 9 | 10 => 5
  | _ => 6

private theorem labels_checked :
    rules.all (fun r => witnessIndices.all (fun i =>
      decide (badLabel r = i) || tenMinus i r)) = true := by decide

private theorem permits_of_label_ne {r : PairRule} (hr : r ∈ rules) {i : Nat}
    (hi : i ∈ witnessIndices) (hne : badLabel r ≠ i) : r ∈ permitted i := by
  have hall := List.all_eq_true.mp labels_checked r hr
  have h := List.all_eq_true.mp hall i hi
  exact List.mem_filter.mpr ⟨hr, by simpa [hne] using h⟩

private theorem nodup_subset_bound (xs ys : List Nat) (hx : xs.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hnot := (List.nodup_cons.mp hx).1
    have hxmem : x ∈ ys := hsub List.mem_cons_self
    let isHead (y : Nat) : Bool := y.beq x
    have htail : xs ⊆ ys.eraseP isHead := by
      intro y hy
      have hyx : y ≠ x := fun heq => hnot (heq ▸ hy)
      have hkeep : ¬ isHead y := fun heq => hyx (Eq.mp Nat.beq_eq heq)
      exact (List.mem_eraseP_of_neg hkeep).mpr (hsub (List.mem_cons_of_mem _ hy))
    have hlen := ih (ys.eraseP isHead) (List.nodup_cons.mp hx).2 htail
    rw [List.length_eraseP_of_mem (p := isHead) hxmem (Nat.beq_refl x)] at hlen
    exact (Nat.le_sub_iff_add_le (List.length_pos_of_mem hxmem)).mp hlen

private theorem missingLabel (rs : List PairRule) (hlen : rs.length ≤ 5) :
    ∃ i ∈ witnessIndices, i ∉ rs.map badLabel := by
  by_cases h : witnessIndices.any (fun i => !(rs.map badLabel).contains i) = true
  · obtain ⟨i, hi, hmissing⟩ := List.any_eq_true.mp h
    exact ⟨i, hi, by simpa using hmissing⟩
  · have hsub : witnessIndices ⊆ rs.map badLabel := by
      intro i hi
      by_cases hm : i ∈ rs.map badLabel
      · exact hm
      · exact False.elim (h (List.any_eq_true.mpr ⟨i, hi, by simpa using hm⟩))
    have hbound := nodup_subset_bound witnessIndices (rs.map badLabel) (by decide) hsub
    change 6 ≤ (rs.map badLabel).length at hbound
    rw [List.length_map] at hbound
    exact False.elim (Nat.not_succ_le_self 5 (Nat.le_trans hbound hlen))

/-- A list of at most five original rules is contained in the permitted
    rules of some witness, even if the list has repetitions. -/
theorem witness_covers_five (rs : List PairRule) (hsub : rs ⊆ rules)
    (hlen : rs.length ≤ 5) : ∃ i < 6, rs ⊆ permitted i := by
  obtain ⟨i, hi, hmissing⟩ := missingLabel rs hlen
  have hib : i < 6 := by
    have hs : witnessIndices = List.range 6 := by decide
    rw [hs] at hi
    exact List.mem_range.mp hi
  refine ⟨i, hib, ?_⟩
  intro r hr
  apply permits_of_label_ne (hsub hr) hi
  intro heq
  exact hmissing (heq ▸ List.mem_map_of_mem hr)

private theorem validCandidate (i : Nat) (hi : i < 6) (r : PairRule) (hr : r ∈ permitted i) :
    oriented i r := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid0 r hr
  · exact valid1 r hr
  · exact valid2 r hr
  · exact valid3 r hr
  · exact valid4 r hr
  · exact valid5 r hr

private theorem candidate_nonzero (i : Nat) (hi : i < 6) :
    ∃ s, digit s ∧ 0 < counter i s 3 := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨f, trivial, by decide⟩
  · exact ⟨d0, trivial, by decide⟩
  · exact ⟨d0, trivial, by decide⟩
  · exact ⟨t, trivial, by decide⟩
  · exact ⟨t, trivial, by decide⟩
  · exact ⟨f, trivial, by decide⟩

/-- No list of at most five original rules forces all additive digit costs
    to vanish in the original exact numerical alphabet. -/
theorem five_rules_admit_positive_cost (rs : List PairRule) (hsub : rs ⊆ rules)
    (hlen : rs.length ≤ 5) :
    ∃ (W : Cost) (ell phi : Nat → Nat),
      WeakMono false W ell phi ∧
      (∀ r ∈ rs, ∀ p, weak (eval false W ell phi r.2 p) (eval false W ell phi r.1 p)) ∧
      ∃ s, digit s ∧ 0 < W s 3 := by
  obtain ⟨i, hi, hs⟩ := witness_covers_five rs hsub hlen
  exact ⟨counter i, zeroCost, zeroCost, allMono i hi,
    fun r hr => validCandidate i hi r (hs hr), candidate_nonzero i hi⟩

end HWOriginalLower
namespace HWOriginalMinimum
open HWShiftCosts

abbrev Forces (rs : List (List Sym × List Sym)) :=
  ∀ W ell phi, WeakMono false W ell phi →
    (∀ r ∈ rs, ∀ p, weak (eval false W ell phi r.2 p) (eval false W ell phi r.1 p)) →
    ∀ s, digit s → ∀ y, W s y = 0

/-- Exact minimum number of the original global LR rule inequalities
    needed to force all additive digit costs to vanish. -/
theorem six_is_minimum :
    (originalSix.length = 6 ∧ originalSix.Nodup ∧ originalSix ⊆ rules ∧ Forces originalSix) ∧
    ∀ rs, rs ⊆ rules → Forces rs → 6 ≤ rs.length := by
  obtain ⟨len, nd, sub⟩ := originalSix_subset
  refine ⟨⟨len,nd,sub,fun _ _ _ M H => originalSix_digit_costs_zero M H⟩, ?_⟩
  intro rs sub forced
  apply Nat.ge_of_not_lt
  intro below
  obtain ⟨W,ell,phi,M,H,s,hd,positive⟩ :=
    HWOriginalLower.five_rules_admit_positive_cost rs sub (by omega)
  have := forced W ell phi M H s hd 3
  omega
end HWOriginalMinimum
#print axioms HWOriginalMinimum.six_is_minimum

namespace HWShiftCosts
open Sym

/-- Read mixed-radix digits from left to right with initial numeric value n. -/
def numericFrom (n : Nat) : List Sym → Nat
  | [] => n
  | s :: w => numericFrom (state s n) w

def canonicalValue (w : List Sym) : Nat := numericFrom 1 w

private theorem shifted_suffix {W ell phi} (Z : ∀ s, digit s → ∀ y, W s y = 0)
    (w : List Sym) (digits : ∀ s ∈ w, digit s) (x n : Nat) (positive : 0 < n) :
    eval true W ell phi (w ++ [R]) (x, n-1) = (x + phi (numericFrom n w - 1), 0) := by
  induction w generalizing n with
  | nil => rfl
  | cons s w ih =>
    have ds := digits s List.mem_cons_self
    have dw (a) (ha : a ∈ w) := digits a (List.mem_cons_of_mem _ ha)
    have ps : 0 < state s n := by
      cases s <;> first | contradiction | (simp only [state]; omega)
    have trans : interp true W ell phi s (x, n-1) = (x, state s n - 1) := by
      have h := digit_interpretation true W ell phi s ds n x positive
      simpa only [lift, down, ite_true, Z s ds, Nat.add_zero] using h
    change eval true W ell phi (w ++ [R]) (interp true W ell phi s (x, n-1)) = _
    rw [trans]
    exact ih dw (state s n) ps

/-- The value of L w R is independent of the spelling of the mixed-radix number. -/
theorem shifted_canonical_score {W ell phi} (Z : ∀ s, digit s → ∀ y, W s y = 0)
    (w : List Sym) (digits : ∀ s ∈ w, digit s) (p : Point) :
    eval true W ell phi (L :: (w ++ [R])) p =
      (p.1 + ell p.2 + phi (canonicalValue w - 1), 0) := by
  rcases p with ⟨x,y⟩
  exact shifted_suffix Z w digits (x + ell y) 1 (by decide)

def cappedCosts : Cost := fun _ _ => 0
def cappedLeft : Nat → Nat := fun _ => 0
def cappedReadout (z : Nat) := min z 2
def strictHW (p q : Point) := p.1 < q.1 ∧ p.2 ≤ q.2

theorem capped_admissible :
    WeakMono true cappedCosts cappedLeft cappedReadout ∧
    AllWeak true cappedCosts cappedLeft cappedReadout := by
  apply (admissible_iff true cappedCosts cappedLeft cappedReadout).mpr
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => Nat.le_refl _, ?_, ?_, ?_⟩
  · intro a b hab
    unfold cappedReadout
    omega
  · intro n hn
    change min (n-1) 2 = 2
    omega
  · intro impossible
    contradiction

theorem capped_strict_mono (s : Sym) (p q : Point) (h : strictHW p q) :
    strictHW (interp true cappedCosts cappedLeft cappedReadout s p)
             (interp true cappedCosts cappedLeft cappedReadout s q) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  obtain ⟨hx,hy⟩ := h
  change x < u at hx
  change y ≤ v at hy
  cases s <;> simp [strictHW, interp, next, state, down, cappedCosts, cappedLeft, cappedReadout] <;> omega

theorem capped_fR_strict_iff (x z : Nat) :
    strictHW (eval true cappedCosts cappedLeft cappedReadout [R] (x,z))
             (eval true cappedCosts cappedLeft cappedReadout [f,R] (x,z)) ↔ z = 0 ∨ z = 1 := by
  simp [strictHW, eval, interp, next, state, cappedCosts, cappedReadout]
  omega

theorem capped_other_rule_equal (r : List Sym × List Sym) (member : r ∈ rules)
    (other : r ≠ ([f,R],[R])) (p : Point) :
    eval true cappedCosts cappedLeft cappedReadout r.1 p =
    eval true cappedCosts cappedLeft cappedReadout r.2 p := by
  rcases p with ⟨x,y⟩
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h <;> subst r
  · exact False.elim (other rfl)
  all_goals apply Prod.ext <;>
    simp [eval, interp, next, state, down, cappedCosts, cappedLeft, cappedReadout] <;> omega

theorem capped_word_score (w : List Sym) (digits : ∀ s ∈ w, digit s) (p : Point) :
    eval true cappedCosts cappedLeft cappedReadout (L :: (w ++ [R])) p =
      (p.1 + min (canonicalValue w - 1) 2, 0) := by
  simpa only [cappedLeft, Nat.add_zero, cappedReadout] using
    (shifted_canonical_score (W := cappedCosts) (ell := cappedLeft) (phi := cappedReadout)
      (fun _ _ _ => rfl) w digits p)

#print axioms shifted_canonical_score
#print axioms capped_admissible
#print axioms capped_strict_mono
#print axioms capped_fR_strict_iff
#print axioms capped_other_rule_equal
#print axioms capped_word_score
end HWShiftCosts

namespace PositiveDigitCosts

/-- In the original alphabet, the L1 boundary inequality can replace L2.
    The indexed inequalities include zero in this alternative proof. -/
theorem six_with_left1 {F T A B C : Nat → Nat}
    (mF : ∀ a b, a ≤ b → F a ≤ F b) (mT : ∀ a b, a ≤ b → T a ≤ T b)
    (mA : ∀ a b, a ≤ b → A a ≤ A b) (mB : ∀ a b, a ≤ b → B a ≤ B b)
    (mC : ∀ a b, a ≤ b → C a ≤ C b)
    (tr : ∀ y, 0 < y → C y ≤ T y)
    (f2 : ∀ y, B y + F (3*y+1) ≤ F y + C (2*y))
    (f1 : ∀ y, A y + T (3*y) ≤ F y + B (2*y))
    (t0 : ∀ y, B y + T (3*y+1) ≤ T y + A (2*y+1))
    (t2 : ∀ y, C y + T (3*y+2) ≤ T y + C (2*y+1))
    (left1 : F 1 + F 2 ≤ B 1) : SixLaws F T A B C := by
  refine ⟨mF,mT,mA,mB,mC,tr,fun y _ => f2 y,f1,t0,fun y _ => t2 y,?_⟩
  have f20 := f2 0
  have f21 := f2 1
  have f22 := f2 2
  have f26 := f2 6
  have f10 := f1 0
  have f11 := f1 1
  have f13 := f1 3
  have t00 := t0 0
  have t01 := t0 1
  have t20 := t2 0
  have t24 := t2 4
  have tr2 := tr 2 (by decide)
  have tr9 := tr 9 (by decide)
  have tr12 := tr 12 (by decide)
  have mf0 := mF 0 1 (by decide)
  have mf1 := mF 1 2 (by decide)
  have mf2 := mF 2 3 (by decide)
  have mf3 := mF 3 4 (by decide)
  have mf4 := mF 4 5 (by decide)
  have mf5 := mF 5 6 (by decide)
  have mf6 := mF 6 7 (by decide)
  have mf7 := mF 7 8 (by decide)
  have mf8 := mF 8 9 (by decide)
  have mf9 := mF 9 10 (by decide)
  have mf10 := mF 10 11 (by decide)
  have mf11 := mF 11 12 (by decide)
  have mf12 := mF 12 13 (by decide)
  have mf13 := mF 13 14 (by decide)
  have mf14 := mF 14 15 (by decide)
  have mf15 := mF 15 16 (by decide)
  have mf16 := mF 16 17 (by decide)
  have mf17 := mF 17 18 (by decide)
  have mf18 := mF 18 19 (by decide)
  have mt2 := mT 2 3 (by decide)
  have mt12 := mT 12 13 (by decide)
  have mt13 := mT 13 14 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMul] at f20 f21 f22 f26 f10 f11 f13 t00 t01 t20 t24
  omega

end PositiveDigitCosts

namespace PositiveDigitCosts

/-- The L1 test also implies both boundary tests using only the positive
    instances of the five remaining rules. -/
theorem positive_with_left1 {F T A B C : Nat → Nat}
    (mF : ∀ a b, a ≤ b → F a ≤ F b) (mT : ∀ a b, a ≤ b → T a ≤ T b)
    (mA : ∀ a b, a ≤ b → A a ≤ A b) (mB : ∀ a b, a ≤ b → B a ≤ B b)
    (mC : ∀ a b, a ≤ b → C a ≤ C b)
    (tr : ∀ y, 0 < y → C y ≤ T y)
    (f2 : ∀ y, 0 < y → B y + F (3*y+1) ≤ F y + C (2*y))
    (f1 : ∀ y, 0 < y → A y + T (3*y) ≤ F y + B (2*y))
    (t0 : ∀ y, 0 < y → B y + T (3*y+1) ≤ T y + A (2*y+1))
    (t2 : ∀ y, 0 < y → C y + T (3*y+2) ≤ T y + C (2*y+1))
    (left1 : F 1 + F 2 ≤ B 1) : Laws F T A B C := by
  refine ⟨mF,mT,mA,mB,mC,tr,f2,f1,t0,t2,?_,?_⟩ <;>
    have htr_2 := tr 2 (by decide) <;>
    have htr_4 := tr 4 (by decide) <;>
    have htr_5 := tr 5 (by decide) <;>
    have htr_35 := tr 35 (by decide) <;>
    have htr_52 := tr 52 (by decide) <;>
    have hf2_1 := f2 1 (by decide) <;>
    have hf2_2 := f2 2 (by decide) <;>
    have hf2_6 := f2 6 (by decide) <;>
    have hf2_26 := f2 26 (by decide) <;>
    have hf1_1 := f1 1 (by decide) <;>
    have hf1_3 := f1 3 (by decide) <;>
    have hf1_13 := f1 13 (by decide) <;>
    have ht0_1 := t0 1 (by decide) <;>
    have ht0_6 := t0 6 (by decide) <;>
    have ht2_17 := t2 17 (by decide) <;>
    have hF_1 := mF 1 2 (by decide) <;>
    have hF_2 := mF 2 3 (by decide) <;>
    have hF_3 := mF 3 4 (by decide) <;>
    have hF_4 := mF 4 6 (by decide) <;>
    have hF_6 := mF 6 7 (by decide) <;>
    have hF_7 := mF 7 13 (by decide) <;>
    have hF_13 := mF 13 19 (by decide) <;>
    have hF_19 := mF 19 26 (by decide) <;>
    have hF_26 := mF 26 79 (by decide) <;>
    have hT_1 := mT 1 2 (by decide) <;>
    have hT_2 := mT 2 3 (by decide) <;>
    have hT_3 := mT 3 4 (by decide) <;>
    have hT_4 := mT 4 5 (by decide) <;>
    have hT_5 := mT 5 6 (by decide) <;>
    have hT_6 := mT 6 8 (by decide) <;>
    have hT_8 := mT 8 9 (by decide) <;>
    have hT_9 := mT 9 10 (by decide) <;>
    have hT_10 := mT 10 12 (by decide) <;>
    have hT_12 := mT 12 17 (by decide) <;>
    have hT_17 := mT 17 18 (by decide) <;>
    have hT_18 := mT 18 19 (by decide) <;>
    have hT_19 := mT 19 35 (by decide) <;>
    have hT_35 := mT 35 39 (by decide) <;>
    have hT_39 := mT 39 52 (by decide) <;>
    have hT_52 := mT 52 53 (by decide) <;>
    have hC_1 := mC 1 2 (by decide) <;>
    have hC_2 := mC 2 4 (by decide) <;>
    have hC_4 := mC 4 5 (by decide) <;>
    have hC_5 := mC 5 12 (by decide) <;>
    have hC_12 := mC 12 17 (by decide) <;>
    have hC_17 := mC 17 35 (by decide) <;>
    have hC_35 := mC 35 52 (by decide) <;>
    simp only [Nat.reduceAdd, Nat.reduceMul] at htr_2 htr_4 htr_5 htr_35 htr_52 hf2_1 hf2_2 hf2_6 hf2_26 hf1_1 hf1_3 hf1_13 ht0_1 ht0_6 ht2_17 <;>
    omega

end PositiveDigitCosts


namespace HWShiftCosts
open Sym

def alternateSix : List (List Sym × List Sym) :=
  [([t,R],[d2,R]), ([f,d2],[d1,f]), ([f,d1],[d0,t]),
   ([t,d0],[d1,t]), ([t,d2],[d2,t]), ([L,d1],[L,f,f])]

theorem alternateSix_subset :
    alternateSix.length = 6 ∧ alternateSix.Nodup ∧ alternateSix ⊆ rules :=
  ⟨rfl, by decide, by decide⟩

abbrev AlternateSixWeak (shift : Bool) (W : Cost) (ell phi : Nat → Nat) :=
  ∀ r ∈ alternateSix, ∀ p, weak (eval shift W ell phi r.2 p) (eval shift W ell phi r.1 p)

theorem alternateSix_laws {shift W ell phi}
    (M : WeakMono shift W ell phi) (H : AlternateSixWeak shift W ell phi) :
    PositiveDigitCosts.Laws (lift shift W f) (lift shift W t)
      (lift shift W d0) (lift shift W d1) (lift shift W d2) := by
  have vf := digit_interpretation shift W ell phi f trivial
  have vt := digit_interpretation shift W ell phi t trivial
  have va := digit_interpretation shift W ell phi d0 trivial
  have vb := digit_interpretation shift W ell phi d1 trivial
  have vc := digit_interpretation shift W ell phi d2 trivial
  apply PositiveDigitCosts.positive_with_left1
    (lift_mono M f trivial) (lift_mono M t trivial) (lift_mono M d0 trivial)
    (lift_mono M d1 trivial) (lift_mono M d2 trivial)
  · intro y hy
    have h := (H ([t,R],[d2,R]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vc y _ hy, interp.eq_2, state, Nat.zero_add] at h
    have hp := phi_mono M _ _ (down_mono shift (show 2*y+1 ≤ 3*y+2 by omega))
    omega
  · intro y hy
    have h := (H ([f,d2],[d1,f]) (by decide) (0, down shift y)).1
    simp only [eval, vf y _ hy, vb y _ hy, state,
      vf (3*y+1) _ (by omega), vc (2*y) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([f,d1],[d0,t]) (by decide) (0, down shift y)).1
    simp only [eval, vf y _ hy, va y _ hy, state,
      vt (3*y) _ (by omega), vb (2*y) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([t,d0],[d1,t]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vb y _ hy, state,
      vt (3*y+1) _ (by omega), va (2*y+1) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([t,d2],[d2,t]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vc y _ hy, state,
      vt (3*y+2) _ (by omega), vc (2*y+1) _ (by omega), Nat.zero_add] at h
    exact h
  · have h := (H ([L,d1],[L,f,f]) (by decide) (0,0)).1
    simp only [eval, interp.eq_1, vf 1 _ (by decide), vb 1 _ (by decide), state,
      vf 2 _ (by decide), Nat.zero_add] at h
    omega

/-- This six-rule set suffices in both the exact and shifted alphabets. -/
theorem alternateSix_costs_zero {shift W ell phi} (M : WeakMono shift W ell phi)
    (H : AlternateSixWeak shift W ell phi) (s : Sym) (hs : digit s) (y : Nat) :
    W s y = 0 := by
  let n := if shift then y + 1 else y
  have hd : down shift n = y := by cases shift <;> simp [n, down]
  obtain ⟨hf, ht, ha, hb, hc⟩ := PositiveDigitCosts.all_zero (alternateSix_laws M H) n
  cases s <;> first | contradiction | simpa [lift, hd] using hf | simpa [lift, hd] using ht |
    simpa [lift, hd] using ha | simpa [lift, hd] using hb | simpa [lift, hd] using hc

end HWShiftCosts

namespace HWOriginalLower
open HWShiftCosts
open HWShiftCosts.Sym

private def shiftCounter (i : Nat) : Cost := fun s y => counter i s (y+1)
private def lowerPoint (p : Point) : Point := (p.1, p.2 - 1)

private theorem lower_weak {p q : Point} (h : weak p q) :
    weak (lowerPoint p) (lowerPoint q) :=
  ⟨h.1, Nat.sub_le_sub_right h.2 1⟩

private theorem shifted_step (i : Nat) (s : Sym) (x n : Nat)
    (hn : 0 < n) :
    interp true (shiftCounter i) zeroCost zeroCost s (x, n-1) =
      lowerPoint (interp false (counter i) zeroCost zeroCost s (x,n)) := by
  have he : n-1+1 = n := by omega
  cases s <;> simp [interp, next, state, shiftCounter, lowerPoint, down, he]

private theorem positive_after_nonR (i : Nat) (s : Sym) (x n : Nat)
    (hn : 0 < n) (hs : s ≠ R) :
    0 < (interp false (counter i) zeroCost zeroCost s (x,n)).2 := by
  cases s <;> first | contradiction | simp [interp, next, state, down] <;> omega

private theorem shifted_mono (i : Nat) (hi : i < 6) :
    WeakMono true (shiftCounter i) zeroCost zeroCost := by
  intro s ⟨x,y⟩ ⟨u,v⟩ h
  have hx : x ≤ u := h.1
  have hy : y ≤ v := h.2
  have hOrig := allMono i hi s (x,y+1) (u,v+1) ⟨hx,by omega⟩
  have e₁ := shifted_step i s x (y+1) (by omega)
  have e₂ := shifted_step i s u (v+1) (by omega)
  simp only [Nat.add_sub_cancel] at e₁ e₂
  rw [e₁,e₂]
  exact lower_weak hOrig

private def terminalR : List Sym → Bool
  | [] => true
  | s :: w => if s = R then w.isEmpty else terminalR w

private theorem eval_lower (i : Nat) (w : List Sym) (hw : terminalR w = true) (p : Point)
    (hp : 0 < p.2) :
    eval true (shiftCounter i) zeroCost zeroCost w (lowerPoint p) =
      lowerPoint (eval false (counter i) zeroCost zeroCost w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨x,n⟩ := p
    have hn : 0 < n := hp
    by_cases hs : s = R
    · subst s
      have hnil : w = [] := by simpa [terminalR] using hw
      subst w
      rfl
    · have htail : terminalR w = true := by simpa [terminalR, hs] using hw
      simp only [eval]
      rw [show lowerPoint (x,n) = (x,n-1) from rfl, shifted_step i s x n hn]
      exact ih htail _ (positive_after_nonR i s x n hn hs)

private theorem terminal_rule_words {r : PairRule} (hr : r ∈ rules) :
    terminalR r.1 = true ∧ terminalR r.2 = true := by
  simp [rules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem shifted_valid (i : Nat) (hi : i < 6) (r : PairRule) (hr : r ∈ permitted i)
    (p : Point) : weak (eval true (shiftCounter i) zeroCost zeroCost r.2 p)
      (eval true (shiftCounter i) zeroCost zeroCost r.1 p) := by
  have ⟨ht1,ht2⟩ := terminal_rule_words (List.mem_filter.mp hr).1
  obtain ⟨x,y⟩ := p
  let q : Point := (x,y+1)
  have he : lowerPoint q = (x,y) := by simp [lowerPoint,q]
  rw [← he, eval_lower i _ ht2 q (by dsimp [q]; omega),
    eval_lower i _ ht1 q (by dsimp [q]; omega)]
  exact lower_weak (validCandidate i hi r hr q)

/-- The six original witnesses remain valid on the shifted positive-state
    alphabet. Any five rules therefore leave a positive shifted digit cost. -/
theorem shifted_five_rules_admit_positive_cost (rs : List PairRule) (hsub : rs ⊆ rules)
    (hlen : rs.length ≤ 5) :
    ∃ (W : Cost) (ell phi : Nat → Nat),
      WeakMono true W ell phi ∧
      (∀ r ∈ rs, ∀ p, weak (eval true W ell phi r.2 p) (eval true W ell phi r.1 p)) ∧
      ∃ s, digit s ∧ 0 < W s 2 := by
  obtain ⟨i, hi, hs⟩ := witness_covers_five rs hsub hlen
  obtain ⟨s, hd, hpos⟩ := candidate_nonzero i hi
  exact ⟨shiftCounter i, zeroCost, zeroCost, shifted_mono i hi,
    fun r hr => shifted_valid i hi r (hs hr), s, hd, hpos⟩

end HWOriginalLower
namespace HWAdditiveMinimum
open HWShiftCosts
abbrev Forces (shift : Bool) (rs : List (List Sym × List Sym)) :=
  ∀ W ell phi, WeakMono shift W ell phi →
    (∀ r ∈ rs, ∀ p, weak (eval shift W ell phi r.2 p) (eval shift W ell phi r.1 p)) →
    ∀ s, digit s → ∀ y, W s y = 0

/-- A common six-rule minimum for additive costs on both numerical alphabets. -/
theorem six_is_minimum (shift : Bool) :
    (alternateSix.length = 6 ∧ alternateSix.Nodup ∧ alternateSix ⊆ rules ∧ Forces shift alternateSix) ∧
    ∀ rs, rs ⊆ rules → Forces shift rs → 6 ≤ rs.length := by
  obtain ⟨len, nd, sub⟩ := alternateSix_subset
  refine ⟨⟨len,nd,sub,fun _ _ _ M H => alternateSix_costs_zero M H⟩, ?_⟩
  intro rs sub forced
  apply Nat.ge_of_not_lt
  intro below
  cases shift with
  | false =>
    obtain ⟨W,ell,phi,M,H,s,hd,positive⟩ :=
      HWOriginalLower.five_rules_admit_positive_cost rs sub (by omega)
    have := forced W ell phi M H s hd 3
    omega
  | true =>
    obtain ⟨W,ell,phi,M,H,s,hd,positive⟩ :=
      HWOriginalLower.shifted_five_rules_admit_positive_cost rs sub (by omega)
    have := forced W ell phi M H s hd 2
    omega
end HWAdditiveMinimum
#print axioms HWAdditiveMinimum.six_is_minimum
/-! Rigidity of positive natural slopes on the exact mixed-base alphabet.
The indexed laws are required only on strictly positive inputs. -/
namespace PositiveDigitSlopes

structure Laws (F T A B C : Nat → Nat) : Prop where
  posF : ∀ a, 0 < F a
  posT : ∀ a, 0 < T a
  posA : ∀ a, 0 < A a
  posB : ∀ a, 0 < B a
  posC : ∀ a, 0 < C a
  monoF : ∀ a b, a ≤ b → F a ≤ F b
  monoT : ∀ a b, a ≤ b → T a ≤ T b
  monoA : ∀ a b, a ≤ b → A a ≤ A b
  monoB : ∀ a b, a ≤ b → B a ≤ B b
  monoC : ∀ a b, a ≤ b → C a ≤ C b
  tR : ∀ y, 0 < y → C y ≤ T y
  f2 : ∀ y, 0 < y → B y * F (3*y+1) ≤ F y * C (2*y)
  f1 : ∀ y, 0 < y → A y * T (3*y) ≤ F y * B (2*y)
  t0 : ∀ y, 0 < y → B y * T (3*y+1) ≤ T y * A (2*y+1)
  t2 : ∀ y, 0 < y → C y * T (3*y+2) ≤ T y * C (2*y+1)
  left0 : T 1 ≤ A 1
  left2 : F 1 * T 2 ≤ C 1

variable {F T A B C : Nat → Nat}

private theorem drop_prod_left {a b c : Nat} (ha : 0 < a) (h : a*b ≤ c) : b ≤ c := by
  have hb : 1*b ≤ a*b := Nat.mul_le_mul_right b ha
  simpa only [Nat.one_mul] using Nat.le_trans hb h

private theorem drop_prod_right {a b c : Nat} (hb : 0 < b) (h : a*b ≤ c) : a ≤ c := by
  rw [Nat.mul_comm] at h
  exact drop_prod_left hb h

private theorem cancel_bound {a b c d : Nat} (hb : 0 < b) (hcb : c ≤ b)
    (h : a*b ≤ c*d) : a ≤ d := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    a*b ≤ c*d := h
    _ ≤ b*d := Nat.mul_le_mul_right d hcb
    _ = d*b := Nat.mul_comm _ _

private theorem base (H : Laws F T A B C) : F 1 = 1 ∧ T 3 = 1 := by
  have tr1 := H.tR 1 (by decide)
  have tr2 := H.tR 2 (by decide)
  have tr3 := H.tR 3 (by decide)
  have t12 := H.monoT 1 2 (by decide)
  have c12 := H.monoC 1 2 (by decide)
  have left := H.left2
  have f1 : F 1 = 1 := by
    have h : F 1 * T 2 ≤ 1 * T 2 := by simpa using Nat.le_trans left (Nat.le_trans tr1 t12)
    have h' := Nat.le_of_mul_le_mul_right h (H.posT 2)
    have hp := H.posF 1
    omega
  rw [f1, Nat.one_mul] at left
  have c1 : C 1 = T 1 := by omega
  have c2 : C 2 = T 2 := by omega
  have step (y : Nat) (positive : 0 < y) (fixed : C y = T y) :
      T (3*y+2) ≤ C (2*y+1) := by
    have h := H.t2 y positive
    rw [fixed] at h
    exact Nat.le_of_mul_le_mul_left h (H.posT y)
  have t5 : T 5 ≤ C 3 := step 1 (by decide) c1
  have t8 : T 8 ≤ C 5 := step 2 (by decide) c2
  have c3 : C 3 = T 3 := by
    have h := H.monoT 3 5 (by decide)
    omega
  have c4 : C 4 = T 4 := by
    have h := H.monoC 3 4 (by decide)
    have k := H.monoT 4 5 (by decide)
    have m := H.tR 4 (by decide)
    omega
  have t11 : T 11 ≤ C 7 := step 3 (by decide) c3
  have t14 : T 14 ≤ C 9 := step 4 (by decide) c4
  have top : T 14 ≤ T 3 := calc
    T 14 ≤ C 9 := t14
    _ ≤ T 9 := H.tR 9 (by decide)
    _ ≤ T 11 := H.monoT 9 11 (by decide)
    _ ≤ C 7 := t11
    _ ≤ T 7 := H.tR 7 (by decide)
    _ ≤ T 8 := H.monoT 7 8 (by decide)
    _ ≤ C 5 := t8
    _ ≤ T 5 := H.tR 5 (by decide)
    _ ≤ C 3 := t5
    _ ≤ T 3 := tr3
  have flat (j : Nat) (lo : 3 ≤ j) (hi : j ≤ 14) : T j = T 3 ∧ C j = T 3 := by
    have a := H.monoT 3 j lo
    have b := H.monoT j 14 hi
    have c := H.monoC 3 j lo
    have d := H.tR j (by omega)
    constructor <;> omega
  have boundedB (k : Nat) (positive : 0 < k) (lo : 3 ≤ 2*k) (hi : 2*k ≤ 14) :
      B k ≤ T 3 := by
    have h := H.f2 k positive
    rw [(flat (2*k) lo hi).2] at h
    exact cancel_bound (H.posF (3*k+1)) (H.monoF k _ (by omega)) h
  have boundedA (k : Nat) (positive : 0 < k) (f : F k = 1)
      (b : B (2*k) ≤ T 3) (t : T (3*k) = T 3) : A k ≤ 1 := by
    have h := H.f1 k positive
    rw [f, Nat.one_mul, t] at h
    apply Nat.le_of_mul_le_mul_right _ (H.posT 3)
    simpa using Nat.le_trans h b
  have a1 := boundedA 1 (by decide) f1 (boundedB 2 (by decide) (by decide) (by decide)) rfl
  have l0 := H.left0
  have p1 := H.posT 1
  have t1 : T 1 = 1 := by omega
  have c2one : C 2 = 1 := by omega
  have wz : B 1 * F 4 ≤ 1 := by
    have h := H.f2 1 (by decide)
    change B 1 * F 4 ≤ F 1 * C 2 at h
    simpa only [f1, c2one, Nat.one_mul] using h
  have f3 : F 3 = 1 := by
    have h := H.monoF 3 4 (by decide)
    have b := drop_prod_left (H.posB 1) wz
    have p := H.posF 3
    omega
  have a3 := boundedA 3 (by decide) f3 (boundedB 6 (by decide) (by decide) (by decide))
    (flat 9 (by decide) (by decide)).1
  have last : B 1 * T 4 ≤ T 1 * A 3 := H.t0 1 (by decide)
  rw [t1, Nat.one_mul] at last
  have final := drop_prod_left (H.posB 1) last
  have t4 := (flat 4 (by decide) (by decide)).1
  have p3 := H.posT 3
  exact ⟨f1, by omega⟩

/-- All five monotone positive slopes are identically one. -/
theorem all_one (H : Laws F T A B C) (n : Nat) :
    F n = 1 ∧ T n = 1 ∧ A n = 1 ∧ B n = 1 ∧ C n = 1 := by
  obtain ⟨f1, t3⟩ := base H
  have TZ (k : Nat) : T k = 1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have pk := H.posT k
      by_cases small : k ≤ 3
      · have h := H.monoT k 3 small
        omega
      let y := (k-2)/2
      have pos : 0 < y := by dsimp [y]; omega
      have sub : 2*y+1 < k := by dsimp [y]; omega
      have bound : k ≤ 3*y+2 := by dsimp [y]; omega
      have a := ih y (by omega)
      have b := ih (2*y+1) sub
      have c := H.tR (2*y+1) (by omega)
      have d := H.t2 y pos
      rw [a, Nat.one_mul] at d
      have e := H.monoT k (3*y+2) bound
      have f := drop_prod_left (H.posC y) d
      omega
  have CZ (k : Nat) : C k = 1 := by
    have a := H.tR (k+1) (by omega)
    have b := TZ (k+1)
    have c := H.monoC k (k+1) (by omega)
    have d := H.posC k
    omega
  have boundF (k : Nat) (positive : 0 < k) : F (3*k+1) ≤ F k := by
    have a := H.f2 k positive
    rw [CZ (2*k), Nat.mul_one] at a
    exact drop_prod_left (H.posB k) a
  have FZ (k : Nat) : F k = 1 := by
    induction k with
    | zero =>
      have a := H.monoF 0 1 (by decide)
      have b := H.posF 0
      omega
    | succ k ih =>
      cases k with
      | zero => exact f1
      | succ k =>
        change F (k+1) = 1 at ih
        change F (k+2) = 1
        have a := boundF (k+1) (by omega)
        have b := H.monoF (k+2) (3*(k+1)+1) (by omega)
        have c := H.posF (k+2)
        omega
  have BZ (k : Nat) : B k = 1 := by
    have a := H.f2 (k+1) (by omega)
    rw [FZ (k+1), FZ (3*(k+1)+1), CZ (2*(k+1)), Nat.mul_one] at a
    have d := H.monoB k (k+1) (by omega)
    have e := H.posB k
    omega
  have AZ (k : Nat) : A k = 1 := by
    have a := H.f1 (k+1) (by omega)
    rw [FZ (k+1), TZ (3*(k+1)), BZ (2*(k+1)), Nat.mul_one] at a
    have d := H.monoA k (k+1) (by omega)
    have e := H.posA k
    omega
  exact ⟨FZ n, TZ n, AZ n, BZ n, CZ n⟩

#print axioms all_one
end PositiveDigitSlopes

namespace StateAffineSlopes
open HWShiftCosts
open HWShiftCosts.Sym

def payload (shift : Bool) : Sym → Nat → Nat
  | L, _ => down shift 1
  | R, _ => 0
  | s, y => next shift s y

def interp (shift : Bool) (S A : Cost) (s : Sym) (p : Point) : Point :=
  (S s p.2 * p.1 + A s p.2, payload shift s p.2)

def eval (shift : Bool) (S A : Cost) : List Sym → Point → Point
  | [], p => p
  | s :: w, p => eval shift S A w (interp shift S A s p)

def strict (p q : Point) : Prop := p.1 < q.1 ∧ p.2 ≤ q.2
abbrev WeakMono (shift : Bool) (S A : Cost) :=
  ∀ s p q, weak p q → weak (interp shift S A s p) (interp shift S A s q)
abbrev StrictMono (shift : Bool) (S A : Cost) :=
  ∀ s p q, strict p q → strict (interp shift S A s p) (interp shift S A s q)
abbrev AllWeak (shift : Bool) (S A : Cost) :=
  ∀ r ∈ rules, ∀ p, weak (eval shift S A r.2 p) (eval shift S A r.1 p)

theorem coefficient_le {a b c d : Nat} (h : ∀ x, a*x+b ≤ c*x+d) : a ≤ c := by
  by_cases hn : a ≤ c
  · exact hn
  have hh : c+1 ≤ a := by omega
  have hm := Nat.mul_le_mul_right (d+1) hh
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hi := h (d+1)
  omega

theorem slope_mono {shift S A} (M : WeakMono shift S A) (s : Sym)
    (a b : Nat) (hab : a ≤ b) : S s a ≤ S s b :=
  coefficient_le (b := A s a) (d := A s b) fun x => (M s (x,a) (x,b) ⟨Nat.le_refl _, hab⟩).1

theorem offset_mono {shift S A} (M : WeakMono shift S A) (s : Sym)
    (a b : Nat) (hab : a ≤ b) : A s a ≤ A s b := by
  simpa only [interp, Nat.mul_zero, Nat.zero_add] using
    (M s (0,a) (0,b) ⟨Nat.le_refl _, hab⟩).1

theorem slope_pos {shift S A} (D : StrictMono shift S A) (s : Sym)
    (y : Nat) : 0 < S s y := by
  have h := (D s (0,y) (1,y) ⟨Nat.zero_lt_succ 0, Nat.le_refl _⟩).1
  simp only [interp, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h
  omega

def gain (shift : Bool) (S : Cost) : List Sym → Nat → Nat
  | [], _ => 1
  | s :: w, y => S s y * gain shift S w (payload shift s y)

def offset (shift : Bool) (S A : Cost) : List Sym → Nat → Nat
  | [], _ => 0
  | s :: w, y =>
    gain shift S w (payload shift s y) * A s y + offset shift S A w (payload shift s y)

theorem eval_fst (shift : Bool) (S A : Cost) (w : List Sym) (x y : Nat) :
    (eval shift S A w (x,y)).1 = gain shift S w y * x + offset shift S A w y := by
  induction w generalizing x y with
  | nil => simp [eval, gain, offset]
  | cons s w ih =>
    change (eval _ _ _ w (S s y * x + A s y, payload shift s y)).1 = _
    rw [ih]
    simp only [gain, offset, Nat.mul_add, ← Nat.mul_assoc]
    ac_rfl

theorem weak_word_gains {shift S A u v}
    (h : ∀ p, weak (eval shift S A u p) (eval shift S A v p)) (y : Nat) :
    gain shift S u y ≤ gain shift S v y := by
  apply coefficient_le
  intro x
  simpa only [eval_fst] using (h (x,y)).1

theorem rule_at_zero {shift S A} (H : AllWeak shift S A) (r) (hr : r ∈ rules) (y : Nat) :
    weak (eval shift S A r.2 (0,y)) (eval shift S A r.1 (0,y)) := H r hr (0,y)

theorem rule_offsets {shift S A} (H : AllWeak shift S A) (r) (hr : r ∈ rules) (y : Nat) :
    offset shift S A r.2 y ≤ offset shift S A r.1 y := by
  simpa only [eval_fst, Nat.mul_zero, Nat.zero_add] using (rule_at_zero H r hr y).1

private theorem down_order (shift : Bool) {n m : Nat} (h : n ≤ m) :
    down shift n ≤ down shift m := by
  cases shift <;> simp [down] <;> omega

private theorem digit_payload (shift : Bool) (s : Sym) (hd : digit s) (n : Nat) (hn : 0 < n) :
    payload shift s (down shift n) = down shift (state s n) := by
  have he : n - 1 + 1 = n := by omega
  cases s <;> try contradiction
  all_goals cases shift <;> simp only [payload, next, down, Bool.false_eq_true, ite_false, ite_true, he]

theorem laws_of_weak {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) : PositiveDigitSlopes.Laws (lift shift S f) (lift shift S t)
      (lift shift S d0) (lift shift S d1) (lift shift S d2) := by
  have pos (s : Sym) (y : Nat) : 0 < lift shift S s y := slope_pos D s _
  have mono (s : Sym) (a b : Nat) (h : a ≤ b) : lift shift S s a ≤ lift shift S s b :=
    slope_mono M s _ _ (down_order shift h)
  have orient (u v : List Sym) (hm : (u,v) ∈ rules) (y : Nat) :=
    weak_word_gains (H (u,v) hm) y
  have pf := digit_payload shift f trivial
  have pt := digit_payload shift t trivial
  have pa := digit_payload shift d0 trivial
  have pb := digit_payload shift d1 trivial
  have pc := digit_payload shift d2 trivial
  refine ⟨pos f, pos t, pos d0, pos d1, pos d2, mono f, mono t, mono d0, mono d1, mono d2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h := orient [t,R] [d2,R] (by decide) (down shift y)
    simp only [gain, Nat.mul_one, pt y hy, pc y hy, state] at h
    have hm := slope_mono M R _ _ (down_order shift (show 2*y+1 ≤ 3*y+2 by omega))
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left _ hm) h) (slope_pos D R _)
  · intro y hy
    have h := orient [f,d2] [d1,f] (by decide) (down shift y)
    simpa only [gain, lift, Nat.mul_one, pf y hy, pb y hy, state] using h
  · intro y hy
    have h := orient [f,d1] [d0,t] (by decide) (down shift y)
    simpa only [gain, lift, Nat.mul_one, pf y hy, pa y hy, state] using h
  · intro y hy
    have h := orient [t,d0] [d1,t] (by decide) (down shift y)
    simpa only [gain, lift, Nat.mul_one, pt y hy, pb y hy, state] using h
  · intro y hy
    have h := orient [t,d2] [d2,t] (by decide) (down shift y)
    simpa only [gain, lift, Nat.mul_one, pt y hy, pc y hy, state] using h
  · have h := orient [L,d0] [L,t] (by decide) 0
    simp only [gain, Nat.mul_one, payload.eq_1] at h
    exact Nat.le_of_mul_le_mul_left h (slope_pos D L 0)
  · have h := orient [L,d2] [L,f,t] (by decide) 0
    simp only [gain, Nat.mul_one, payload.eq_1, pf 1 (by decide), state] at h
    exact Nat.le_of_mul_le_mul_left h (slope_pos D L 0)

theorem digit_slopes_one {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) (s : Sym) (hs : digit s) (y : Nat) : S s y = 1 := by
  let n := if shift then y + 1 else y
  have hd : down shift n = y := by cases shift <;> simp [n, down]
  obtain ⟨hf, ht, ha, hb, hc⟩ := PositiveDigitSlopes.all_one (laws_of_weak M D H) n
  cases s <;> first | contradiction | simpa [lift, hd] using hf | simpa [lift, hd] using ht |
    simpa [lift, hd] using ha | simpa [lift, hd] using hb | simpa [lift, hd] using hc

end StateAffineSlopes

/-! Downstream cost rigidity once all digit slopes are one. Boundary slopes
remain state dependent throughout. Both coordinates use the same virtual
positive numeric input when extracting the additive laws. -/
namespace StateAffineCosts

open HWShiftCosts (Sym Point Cost digit down next state rules lift ReadoutShape)
open HWShiftCosts.Sym
open StateAffineSlopes (payload interp eval WeakMono StrictMono AllWeak offset_mono slope_mono slope_pos)

abbrev UnitDigitSlopes (S : Cost) : Prop := ∀ s, digit s → ∀ y, S s y = 1

private theorem oddBeforeTernary (shift : Bool) (y : Nat) : next shift t y ≤ next shift d2 y := by
  cases shift <;> simp [next, state] <;> omega

private theorem rightRuleFirst {shift S A} (H : AllWeak shift S A) (U : UnitDigitSlopes S)
    (x y : Nat) :
    S R (next shift d2 y) * (x + A d2 y) + A R (next shift d2 y) ≤
      S R (next shift t y) * (x + A t y) + A R (next shift t y) := by
  have h := (H ([t,R],[d2,R]) (by decide) (x,y)).1
  simpa only [eval, interp, payload, U t trivial, U d2 trivial, Nat.one_mul] using h

/-- The two post-digit slopes compared by tR agree despite endogenous scaling. -/
theorem rightSlopePairEq {shift S A} (M : WeakMono shift S A) (H : AllWeak shift S A)
    (U : UnitDigitSlopes S) (y : Nat) : S R (next shift t y) = S R (next shift d2 y) := by
  apply Nat.le_antisymm (slope_mono M R _ _ (oddBeforeTernary shift y))
  have h := StateAffineSlopes.weak_word_gains (H ([t,R],[d2,R]) (by decide)) y
  simpa only [StateAffineSlopes.gain, payload, U t trivial, U d2 trivial,
    Nat.mul_one, Nat.one_mul] using h

private theorem tR_digit_cost_le {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) (U : UnitDigitSlopes S) (y : Nat) : A d2 y ≤ A t y := by
  have h := rightRuleFirst H U 0 y
  simp only [Nat.zero_add, ← rightSlopePairEq M H U y] at h
  have ordered := offset_mono M R _ _ (oddBeforeTernary shift y)
  have scaled : S R (next shift t y) * A d2 y ≤ S R (next shift t y) * A t y := by omega
  exact Nat.le_of_mul_le_mul_left scaled (slope_pos D R _)

private theorem digitAtVirtual {shift S A} (U : UnitDigitSlopes S)
    (s : Sym) (hs : digit s) (n x : Nat) (hn : 0 < n) :
    interp shift S A s (x, down shift n) =
      (x + lift shift A s n, down shift (state s n)) := by
  simp only [interp, U s hs, Nat.one_mul, lift, StateAffineSlopes.digit_payload shift s hs n hn]

private theorem liftOffsetMono {shift S A} (M : WeakMono shift S A)
    (s : Sym) (a b : Nat) (h : a ≤ b) : lift shift A s a ≤ lift shift A s b := by
  apply offset_mono M
  cases shift <;> simp [down] <;> omega

/-- At x = 0, the relevant globally weak rules induce the positive additive laws. -/
theorem costLaws {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) (U : UnitDigitSlopes S) :
    PositiveDigitCosts.Laws (lift shift A f) (lift shift A t)
      (lift shift A d0) (lift shift A d1) (lift shift A d2) := by
  have vf := digitAtVirtual (shift := shift) (A := A) U f trivial
  have vt := digitAtVirtual (shift := shift) (A := A) U t trivial
  have va := digitAtVirtual (shift := shift) (A := A) U d0 trivial
  have vb := digitAtVirtual (shift := shift) (A := A) U d1 trivial
  have vc := digitAtVirtual (shift := shift) (A := A) U d2 trivial
  refine ⟨liftOffsetMono M f, liftOffsetMono M t, liftOffsetMono M d0,
    liftOffsetMono M d1, liftOffsetMono M d2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    exact tR_digit_cost_le M D H U (down shift y)
  · intro y hy
    have h := (H ([f,d2],[d1,f]) (by decide) (0, down shift y)).1
    simp only [eval, vf y _ hy, vb y _ hy, state,
      vf (3*y+1) _ (by omega), vc (2*y) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([f,d1],[d0,t]) (by decide) (0, down shift y)).1
    simp only [eval, vf y _ hy, va y _ hy, state,
      vt (3*y) _ (by omega), vb (2*y) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([t,d0],[d1,t]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vb y _ hy, state,
      vt (3*y+1) _ (by omega), va (2*y+1) _ (by omega), Nat.zero_add] at h
    exact h
  · intro y hy
    have h := (H ([t,d2],[d2,t]) (by decide) (0, down shift y)).1
    simp only [eval, vt y _ hy, vc y _ hy, state,
      vt (3*y+2) _ (by omega), vc (2*y+1) _ (by omega), Nat.zero_add] at h
    exact h
  · have left : interp shift S A L (0,0) = (A L 0, down shift 1) := by
      simp only [interp, payload, Nat.mul_zero, Nat.zero_add]
    have h := (H ([L,d0],[L,t]) (by decide) (0,0)).1
    simp only [eval, left, vt 1 _ (by decide), va 1 _ (by decide)] at h
    omega
  · have left : interp shift S A L (0,0) = (A L 0, down shift 1) := by
      simp only [interp, payload, Nat.mul_zero, Nat.zero_add]
    have h := (H ([L,d2],[L,f,t]) (by decide) (0,0)).1
    simp only [eval, left, vf 1 _ (by decide), vc 1 _ (by decide), state,
      vt 2 _ (by decide)] at h
    omega

/-- Every digit offset vanishes in both the original and shifted coordinates. -/
theorem digit_costs_zero_of_unit_slopes {shift S A} (M : WeakMono shift S A)
    (D : StrictMono shift S A) (H : AllWeak shift S A) (U : UnitDigitSlopes S)
    (s : Sym) (hs : digit s) (y : Nat) : A s y = 0 := by
  let n := if shift then y + 1 else y
  have hd : down shift n = y := by cases shift <;> simp [n, down]
  obtain ⟨hf, ht, ha, hb, hc⟩ := PositiveDigitCosts.all_zero (costLaws M D H U) n
  cases s <;> first | contradiction | simpa [lift, hd] using hf | simpa [lift, hd] using ht |
    simpa [lift, hd] using ha | simpa [lift, hd] using hb | simpa [lift, hd] using hc

/-- Reuse the upstream slope theorem to obtain unconditional digit-offset rigidity. -/
theorem digit_costs_zero {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) (s : Sym) (hs : digit s) (y : Nat) : A s y = 0 :=
  digit_costs_zero_of_unit_slopes M D H (StateAffineSlopes.digit_slopes_one M D H) s hs y

/-- With zero digit offsets, tR also forces equality of the two right offsets. -/
theorem rightOffsetPairEq {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) (U : UnitDigitSlopes S) (y : Nat) :
    A R (next shift t y) = A R (next shift d2 y) := by
  apply Nat.le_antisymm (offset_mono M R _ _ (oddBeforeTernary shift y))
  have h := rightRuleFirst H U 0 y
  simpa only [digit_costs_zero_of_unit_slopes M D H U t trivial y,
    digit_costs_zero_of_unit_slopes M D H U d2 trivial y, Nat.add_zero,
    Nat.mul_zero, Nat.zero_add] using h

theorem rightSlopeShape {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) : ReadoutShape shift (S R) :=
  HWShiftCosts.readout_shape (slope_mono M R) (fun y =>
    Nat.le_of_eq (rightSlopePairEq M H (StateAffineSlopes.digit_slopes_one M D H) y).symm)

theorem rightOffsetShape {shift S A} (M : WeakMono shift S A) (D : StrictMono shift S A)
    (H : AllWeak shift S A) : ReadoutShape shift (A R) :=
  HWShiftCosts.readout_shape (offset_mono M R) (fun y =>
    Nat.le_of_eq (rightOffsetPairEq M D H (StateAffineSlopes.digit_slopes_one M D H) y).symm)

end StateAffineCosts

#print axioms StateAffineSlopes.digit_slopes_one
#print axioms StateAffineCosts.digit_costs_zero
#print axioms StateAffineCosts.rightSlopeShape
#print axioms StateAffineCosts.rightOffsetShape

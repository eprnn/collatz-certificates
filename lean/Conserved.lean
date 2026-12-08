/- A saturating two-coordinate Hofbauer–Waldmann interpretation of Collatz-T. -/
namespace HW2SixDrops

inductive Symbol where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq

open Symbol
abbrev Point := Nat × Nat

def rules : List (List Symbol × List Symbol) :=
  [([f,R],[R]), ([t,R],[d2,R]), ([f,d0],[d0,f]), ([f,d1],[d0,t]),
   ([f,d2],[d1,f]), ([t,d0],[d1,t]), ([t,d1],[d2,f]), ([t,d2],[d2,t]),
   ([L,d0],[L,t]), ([L,d1],[L,f,f]), ([L,d2],[L,f,t])]

private def gF : Nat → Nat
  | 0 | 1 => 0
  | 2 => 1
  | 3 | 4 => 2
  | _ => 3

private def gT : Nat → Nat
  | 0 | 1 | 2 => 0
  | _ => 1

private def gZero : Nat → Nat
  | 0 | 1 | 2 | 3 | 4 => 0
  | _ => 1

private def gOne : Nat → Nat
  | 0 | 1 | 2 | 3 => 0
  | 4 => 1
  | _ => 2

def g : Symbol → Nat → Nat
  | f => gF
  | t | d2 => gT
  | d0 => gZero
  | d1 => gOne
  | L | R => fun _ => 0

def digit (s : Symbol) (p : Point) : Point := (p.1 + (p.2 - g s p.2), g s p.2)

def I : Symbol → Point → Point
  | L => fun p => (p.1, 5)
  | R => fun p => (p.1, 0)
  | s => digit s

def eval : List Symbol → Point → Point
  | [], p => p
  | s :: w, p => eval w (I s p)

def weak (p q : Point) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def strict (p q : Point) : Prop := p.1 < q.1 ∧ p.2 ≤ q.2

private theorem saturated (s : Symbol) (y : Nat) (hy : 5 ≤ y) : g s y = g s 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, y = 5 + k := ⟨y - 5, by omega⟩
  have concrete : 5 + k = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k)))) := by omega
  rw [concrete]
  cases s <;> rfl

private theorem adjacent (s : Symbol) (y : Nat) : g s y ≤ g s (y+1) ∧ g s (y+1) ≤ g s y + 1 := by
  by_cases large : 5 ≤ y
  · rw [saturated s y large, saturated s (y+1) (by omega)]
    omega
  · have small : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl <;> cases s <;> decide

theorem gLeInput (s : Symbol) (y : Nat) : g s y ≤ y := by
  induction y with
  | zero => cases s <;> decide
  | succ y ih =>
    have h := (adjacent s y).2
    omega

private theorem bothMonotone (s : Symbol) {y z : Nat} (h : y ≤ z) :
    g s y ≤ g s z ∧ y - g s y ≤ z - g s z := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step z _ ih =>
    have next := adjacent s z
    change g s y ≤ g s (z+1) ∧ y - g s y ≤ (z+1) - g s (z+1)
    omega

theorem weakMono (s : Symbol) (p q : Point) (h : weak p q) : weak (I s p) (I s q) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  change x ≤ u ∧ y ≤ v at h
  have hy := bothMonotone s h.2
  cases s <;> simp only [I, digit, weak] <;> omega

theorem strictMono (s : Symbol) (p q : Point) (h : strict p q) : strict (I s p) (I s q) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  change x < u ∧ y ≤ v at h
  have hy := bothMonotone s h.2
  cases s <;> simp only [I, digit, strict] <;> omega

/-- The buffered increment equals the displayed natural-subtraction formula. -/
theorem digitFormula (s : Symbol) (x y : Nat) : digit s (x,y) = (x+y-g s y, g s y) := by
  have h := gLeInput s y
  simp only [digit, Prod.mk.injEq, and_true]
  omega

set_option maxHeartbeats 1500000 in
theorem weakAll : ∀ r ∈ rules, ∀ p, weak (eval r.2 p) (eval r.1 p) := by
  intro r hr ⟨x, y⟩
  have small : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ 5 ≤ y := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | large
  all_goals simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eval, I, digit, weak]
  all_goals try simp only [saturated _ y large]
  all_goals simp only [g, gF, gT, gZero, gOne] <;> omega

theorem bareEqualAtHiddenZero (r : List Symbol × List Symbol) (hr : r ∈ rules) (x : Nat) :
    eval r.1 (x, 0) = eval r.2 (x, 0) := by
  simp [rules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem noUniformStrictRule (r : List Symbol × List Symbol) (hr : r ∈ rules) :
    ¬∀ p, strict (eval r.2 p) (eval r.1 p) := by
  intro all
  have rise := (all (0,0)).1
  rw [bareEqualAtHiddenZero r hr 0] at rise
  exact Nat.lt_irrefl _ rise

theorem nonAffineF : ¬∃ a b c : Nat, ∀ x y, (I f (x,y)).2 = a*x + b*y + c := by
  rintro ⟨a, b, c, linear⟩
  have atZero := linear 0 0
  have atOne := linear 0 1
  have atTwo := linear 0 2
  simp [I, digit, g, gF] at atZero atOne atTwo
  omega

def shortcut (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

def binaryTail (n : Nat) : List Symbol :=
  if 1 < n then binaryTail (n / 2) ++ [if n % 2 = 0 then f else t] else []
termination_by n
decreasing_by omega

def canonicalWord (n : Nat) : List Symbol := L :: binaryTail n ++ [R]

private theorem words :
    canonicalWord 1 = [L,R] ∧ canonicalWord 2 = [L,f,R] ∧ canonicalWord 3 = [L,t,R] ∧
    canonicalWord 4 = [L,f,f,R] ∧ canonicalWord 5 = [L,f,t,R] ∧
    canonicalWord 6 = [L,t,f,R] ∧ canonicalWord 8 = [L,f,f,f,R] ∧
    canonicalWord 10 = [L,f,t,f,R] ∧ canonicalWord 16 = [L,f,f,f,f,R] := by
  have b1 : binaryTail 1 = [] := by rw [binaryTail, ite_eq_right (by decide : ¬1 < 1)]
  have b2 : binaryTail 2 = [f] := by rw [binaryTail, ite_eq_left (by decide : 1 < 2)]; change binaryTail 1 ++ [f] = _; rw [b1]; rfl
  have b3 : binaryTail 3 = [t] := by rw [binaryTail, ite_eq_left (by decide : 1 < 3)]; change binaryTail 1 ++ [t] = _; rw [b1]; rfl
  have b4 : binaryTail 4 = [f,f] := by rw [binaryTail, ite_eq_left (by decide : 1 < 4)]; change binaryTail 2 ++ [f] = _; rw [b2]; rfl
  have b5 : binaryTail 5 = [f,t] := by rw [binaryTail, ite_eq_left (by decide : 1 < 5)]; change binaryTail 2 ++ [t] = _; rw [b2]; rfl
  have b6 : binaryTail 6 = [t,f] := by rw [binaryTail, ite_eq_left (by decide : 1 < 6)]; change binaryTail 3 ++ [f] = _; rw [b3]; rfl
  have b8 : binaryTail 8 = [f,f,f] := by rw [binaryTail, ite_eq_left (by decide : 1 < 8)]; change binaryTail 4 ++ [f] = _; rw [b4]; rfl
  have b10 : binaryTail 10 = [f,t,f] := by rw [binaryTail, ite_eq_left (by decide : 1 < 10)]; change binaryTail 5 ++ [f] = _; rw [b5]; rfl
  have b16 : binaryTail 16 = [f,f,f,f] := by rw [binaryTail, ite_eq_left (by decide : 1 < 16)]; change binaryTail 8 ++ [f] = _; rw [b8]; rfl
  simp [canonicalWord, b1, b2, b3, b4, b5, b6, b8, b10, b16]

theorem sixDrops (n : Nat) (hn : n ∈ [2,4,6,8,10,16]) (p : Point) :
    strict (eval (canonicalWord (shortcut n)) p) (eval (canonicalWord n) p) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨w1,w2,w3,w4,w5,w6,w8,w10,w16⟩ := words
  simp at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [shortcut, Nat.reduceMod, Nat.reduceDiv, ite_true, w1, w2, w3, w4, w5, w6, w8, w10, w16]
  all_goals simp only [eval, I, digit, g, gF, gT, strict] <;> omega

private theorem evalAppend (u v : List Symbol) (p : Point) : eval (u ++ v) p = eval v (eval u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons s u ih => exact ih (I s p)

private theorem binaryDigits (n : Nat) : ∀ s ∈ binaryTail n, s = f ∨ s = t := by
  rw [binaryTail]
  split
  · intro s hs
    rcases List.mem_append.mp hs with prior | last
    · exact binaryDigits (n / 2) s prior
    · have hlast := List.mem_singleton.mp last
      split at hlast <;> simp [hlast]
  · simp
termination_by n
decreasing_by omega

private theorem fourDigits {n : Nat} (hn : 16 ≤ n) : 4 ≤ (binaryTail n).length := by
  rw [binaryTail, ite_eq_left (show 1 < n by omega),
    List.length_append, binaryTail, ite_eq_left (show 1 < n / 2 by omega),
    List.length_append, binaryTail, ite_eq_left (show 1 < n / 2 / 2 by omega),
    List.length_append, binaryTail, ite_eq_left (show 1 < n / 2 / 2 / 2 by omega)]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem digitsFixZero (w : List Symbol) (h : ∀ s ∈ w, s = f ∨ s = t) (x : Nat) :
    eval w (x,0) = (x,0) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have tail : ∀ a ∈ w, a = f ∨ a = t := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases h s List.mem_cons_self with rfl | rfl <;> exact ih tail

private theorem fourFlush (w : List Symbol) (length : 4 ≤ w.length)
    (digits : ∀ s ∈ w, s = f ∨ s = t) (x : Nat) : eval w (x,5) = (x+5,0) := by
  rcases w with _ | ⟨a, w⟩
  · simp at length
  rcases w with _ | ⟨b, w⟩
  · simp at length
  rcases w with _ | ⟨c, w⟩
  · simp at length
  rcases w with _ | ⟨d, w⟩
  · simp at length
  have da := digits a List.mem_cons_self
  have db := digits b (by simp)
  have dc := digits c (by simp)
  have dd := digits d (by simp)
  have tail : ∀ s ∈ w, s = f ∨ s = t := fun s hs => digits s (by simp [hs])
  rcases da with rfl | rfl <;> rcases db with rfl | rfl <;> rcases dc with rfl | rfl <;>
    rcases dd with rfl | rfl <;> exact digitsFixZero w tail (x+5)

def readout (n : Nat) : Nat := (eval (canonicalWord n) (0,0)).1

private def shift (x : Nat) (p : Point) : Point := (x+p.1,p.2)

private theorem evalShift (w : List Symbol) (x : Nat) (p : Point) :
    eval w (shift x p) = shift x (eval w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    have step : I s (shift x p) = shift x (I s p) := by
      cases s <;> simp [I, shift, digit, Nat.add_assoc]
    simp only [eval, step, ih]

theorem canonicalEval (n : Nat) (p : Point) : eval (canonicalWord n) p = (p.1+readout n,0) := by
  obtain ⟨x,y⟩ := p
  unfold readout canonicalWord
  change eval (binaryTail n ++ [R]) (x,5) = (x+(eval (binaryTail n ++ [R]) (0,5)).1,0)
  have h := evalShift (binaryTail n ++ [R]) x (0,5)
  change eval (binaryTail n ++ [R]) (x,5) = shift x (eval (binaryTail n ++ [R]) (0,5)) at h
  rw [h, evalAppend]
  rfl

private theorem readoutLarge {n : Nat} (hn : 16 ≤ n) : readout n = 5 := by
  unfold readout canonicalWord
  change (eval (binaryTail n ++ [R]) (0,5)).1 = 5
  rw [evalAppend, fourFlush _ (fourDigits hn) (binaryDigits n) 0]
  rfl

private def tailFuel : Nat → Nat → List Symbol
  | 0, _ => []
  | fuel+1, n => if 1 < n then tailFuel fuel (n/2) ++ [if n%2 = 0 then f else t] else []

private theorem tailFuelCorrect (fuel n : Nat) (enough : n ≤ fuel) : tailFuel fuel n = binaryTail n := by
  induction fuel generalizing n with
  | zero =>
    have zero : n = 0 := by omega
    subst n
    rw [binaryTail, ite_eq_right (by decide : ¬1 < 0)] <;> rfl
  | succ fuel ih =>
    by_cases large : 1 < n
    · rw [binaryTail, ite_eq_left large, tailFuel, ite_eq_left large, ih (n/2) (by omega)]
    · rw [binaryTail, ite_eq_right large, tailFuel, ite_eq_right large]

private def finiteReadout (n : Nat) : Nat := (eval (L :: tailFuel 64 n ++ [R]) (0,0)).1

private theorem finiteMatches (n : Nat) (small : n ≤ 64) : finiteReadout n = readout n := by
  unfold finiteReadout readout canonicalWord
  rw [tailFuelCorrect 64 n small]

private theorem finiteStrict : ∀ n : Fin 32,
    (finiteReadout (shortcut n.val) < finiteReadout n.val) ↔ n.val ∈ [2,4,6,8,10,16] := by decide

theorem canonicalStrictIff (n : Nat) (p : Point) :
    strict (eval (canonicalWord (shortcut n)) p) (eval (canonicalWord n) p) ↔ n ∈ [2,4,6,8,10,16] := by
  rw [canonicalEval, canonicalEval]
  change (p.1 + readout (shortcut n) < p.1 + readout n ∧ 0 ≤ 0) ↔ _
  simp only [Nat.add_lt_add_iff_left, Nat.le_refl, and_true]
  by_cases large : 32 ≤ n
  · have stepLarge : 16 ≤ shortcut n := by unfold shortcut; split <;> omega
    rw [readoutLarge stepLarge, readoutLarge (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have stepSmall : shortcut n ≤ 64 := by unfold shortcut; split <;> omega
    rw [←finiteMatches _ stepSmall, ←finiteMatches n (by omega)]
    exact finiteStrict ⟨n, by omega⟩

end HW2SixDrops
/-! Global ceiling for the conserved-potential hidden-state family. No bound on
the number of hidden states occurs in the hypotheses. The only weak shortcut
steps used start at positive integers strictly greater than one. -/
namespace CollatzConservedCeiling

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

structure Laws (h f t z o g : Nat → Nat) : Prop where
  even : ∀ n, 0 < n → h (2*n) = f (h n)
  odd : ∀ n, 0 < n → h (2*n+1) = t (h n)
  three0 : ∀ n, 0 < n → h (3*n) = z (h n)
  three1 : ∀ n, 0 < n → h (3*n+1) = o (h n)
  three2 : ∀ n, 0 < n → h (3*n+2) = g (h n)
  regF : ∀ x, f x ≤ x
  monoT : ∀ a b, a ≤ b → t a ≤ t b
  monoG : ∀ a b, a ≤ b → g a ≤ g b
  weak : ∀ n, 2 ≤ n → h n ≤ h (step n)

variable {h f t z o g : Nat → Nat}

private structure Base (h f t : Nat → Nat) : Prop where
  h35 : h 3 = h 5
  h58 : h 5 = h 8
  h76 : h 7 = h 6
  block : ∀ n, 9 ≤ n → n < 18 → h n = h 6
  fFix : f (h 6) = h 6
  tFix : t (h 6) = h 6

private theorem base (H : Laws h f t z o g) : Base h f t := by
  have h21 : h 2 ≤ h 1 := calc
    h 2 = f (h 1) := H.even 1 (by decide)
    _ ≤ h 1 := H.regF _
  have h35 : h 3 = h 5 := Nat.le_antisymm (H.weak 3 (by decide)) (calc
    h 5 = t (h 2) := H.odd 2 (by decide)
    _ ≤ t (h 1) := H.monoT _ _ h21
    _ = h 3 := (H.odd 1 (by decide)).symm)
  have h58 : h 5 = h 8 := Nat.le_antisymm (H.weak 5 (by decide)) (calc
    h 8 = g (h 2) := H.three2 2 (by decide)
    _ ≤ g (h 1) := H.monoG _ _ h21
    _ = h 5 := (H.three2 1 (by decide)).symm)
  have liftEq (m : Nat → Nat) (F : Nat → Nat) (rec : ∀ n, 0 < n → h (m n) = F (h n))
      (a b : Nat) (ha : 0 < a) (hb : 0 < b) (eqn : h a = h b) : h (m a) = h (m b) :=
    (rec a ha).trans ((congrArg F eqn).trans (rec b hb).symm)
  have h610 : h 6 = h 10 := liftEq _ _ H.even 3 5 (by decide) (by decide) h35
  have h616 : h 6 = h 16 := liftEq _ _ H.even 3 8 (by decide) (by decide) (h35.trans h58)
  have h711 : h 7 = h 11 := liftEq _ _ H.odd 3 5 (by decide) (by decide) h35
  have h717 : h 7 = h 17 := liftEq _ _ H.odd 3 8 (by decide) (by decide) (h35.trans h58)
  have h1025 : h 10 = h 25 := liftEq _ _ H.three1 3 8 (by decide) (by decide) (h35.trans h58)
  have h67 : h 6 ≤ h 7 := calc
    h 6 = h 25 := h610.trans h1025
    _ ≤ h 38 := H.weak 25 (by decide)
    _ ≤ h 19 := H.weak 38 (by decide)
    _ ≤ h 29 := H.weak 19 (by decide)
    _ ≤ h 44 := H.weak 29 (by decide)
    _ ≤ h 22 := H.weak 44 (by decide)
    _ ≤ h 11 := H.weak 22 (by decide)
    _ = h 7 := h711.symm
  have h713 : h 7 ≤ h 13 := calc
    h 7 = h 17 := h717
    _ ≤ h 26 := H.weak 17 (by decide)
    _ ≤ h 13 := H.weak 26 (by decide)
  have h1320 : h 13 ≤ h 20 := H.weak 13 (by decide)
  have h206 : h 20 ≤ h 6 := h610.symm ▸ (H.weak 20 (by decide) : h 20 ≤ h 10)
  have h136 : h 13 = h 6 := Nat.le_antisymm (Nat.le_trans h1320 h206) (Nat.le_trans h67 h713)
  have h76 : h 7 = h 6 := Nat.le_antisymm (h136 ▸ h713) h67
  have h206eq := Nat.le_antisymm h206 (h136 ▸ h1320)
  have fFix : f (h 6) = h 6 := calc
    f (h 6) = f (h 10) := congrArg f h610
    _ = h 20 := (H.even 10 (by decide)).symm
    _ = h 6 := h206eq
  have tFix : t (h 6) = h 6 := (H.odd 6 (by decide)).symm.trans h136
  have h156 : h 15 = h 6 := (H.odd 7 (by decide)).trans ((congrArg t h76).trans tFix)
  have h915 : h 9 = h 15 := liftEq _ _ H.three0 3 5 (by decide) (by decide) h35
  refine ⟨h35, h58, h76, ?_, fFix, tFix⟩
  intro n hn hsmall
  have casesN : n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h915.trans h156
  · exact h610.symm
  · exact h711.symm.trans h76
  · exact (H.even 6 (by decide)).trans fFix
  · exact h136
  · exact (H.even 7 (by decide)).trans ((congrArg f h76).trans fFix)
  · exact h156
  · exact h616.symm
  · exact h717.symm.trans h76

theorem low_equalities (H : Laws h f t z o g) : h 3 = h 5 ∧ h 5 = h 8 ∧ h 7 = h 6 :=
  ⟨(base H).h35, (base H).h58, (base H).h76⟩

theorem plateau (H : Laws h f t z o g) {n : Nat} (hn : 9 ≤ n) : h n = h 6 := by
  have B := base H
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 18
    · exact B.block n hn small
    have pos : 0 < n/2 := by omega
    have prev := ih (n/2) (by omega) (by omega)
    by_cases even : n%2=0
    · calc
        h n = h (2*(n/2)) := congrArg h (by omega)
        _ = f (h (n/2)) := H.even _ pos
        _ = h 6 := (congrArg f prev).trans B.fFix
    · calc
        h n = h (2*(n/2)+1) := congrArg h (by omega)
        _ = t (h (n/2)) := H.odd _ pos
        _ = h 6 := (congrArg t prev).trans B.tFix

theorem strict_only (H : Laws h f t z o g) {n : Nat} (hn : 2 ≤ n) (hs : h n < h (step n)) :
    n=2 ∨ n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=16 := by
  have B := base H
  by_cases big : 9 ≤ n
  · have eqn := plateau H big
    by_cases next : 9 ≤ step n
    · rw [eqn, plateau H next] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    have casesN : n=10 ∨ n=12 ∨ n=14 ∨ n=16 := by
      unfold step at next
      split at next <;> omega
    rcases casesN with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · change h 12 < h 6 at hs
      rw [eqn] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    · change h 14 < h 7 at hs
      rw [eqn, B.h76] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · have casesN : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · change h 3 < h 5 at hs
      rw [B.h35] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    · exact Or.inr (Or.inl rfl)
    · change h 5 < h 8 at hs
      rw [B.h58] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · change h 7 < h 11 at hs
      rw [B.h76, plateau H (by decide : 9 ≤ 11)] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem strict_only_positive (H : Laws h f t z o g) {n : Nat} (hn : 0 < n) (hs : h n < h (step n)) :
    n=2 ∨ n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=16 := by
  by_cases two : 2 ≤ n
  · exact strict_only H two hs
  have eqn : n=1 := by omega
  subst n
  change h 1 < h 2 at hs
  have h2 : h 2 = f (h 1) := H.even 1 (by decide)
  rw [h2] at hs
  exact False.elim (Nat.not_lt_of_ge (H.regF _) hs)

#print axioms low_equalities
#print axioms plateau
#print axioms strict_only
#print axioms strict_only_positive

end CollatzConservedCeiling
namespace ConservedInterpretations
open HW2SixDrops (Symbol rules weak strict binaryTail canonicalWord)
open HW2SixDrops.Symbol

/-- Each digit moves hidden mass into the first coordinate. The end markers
    initialize and read the hidden coordinate. -/
def interp (K : Nat) (G : Symbol → Nat → Nat) : Symbol → Nat × Nat → Nat × Nat
  | L, (x,_) => (x,K)
  | R, (x,_) => (x,0)
  | s, (x,y) => (x+(y-G s y), G s y)

def ev (K : Nat) (G : Symbol → Nat → Nat) : List Symbol → Nat × Nat → Nat × Nat
  | [], p => p
  | s :: w, p => ev K G w (interp K G s p)

abbrev AllWeak (K : Nat) (G : Symbol → Nat → Nat) :=
  ∀ r ∈ rules, ∀ p, weak (ev K G r.2 p) (ev K G r.1 p)

def digitSym : Symbol → Prop | L | R => False | _ => True

def hidden (K : Nat) (G : Symbol → Nat → Nat) (n : Nat) : Nat :=
  if 1 < n then G (if n % 2 = 0 then f else t) (hidden K G (n / 2)) else K
termination_by n
decreasing_by omega

private theorem heven (n : Nat) (hn : 0 < n) :
    hidden K G (2*n) = G f (hidden K G n) := by
  rw [hidden, ite_eq_left (by omega)]
  simp

private theorem hodd (n : Nat) (hn : 0 < n) :
    hidden K G (2*n+1) = G t (hidden K G n) := by
  rw [hidden, ite_eq_left (by omega)]
  simp [show (2*n+1)/2=n by omega]

private theorem hone : hidden K G 1 = K := by rw [hidden]; simp

structure Carries (G : Symbol → Nat → Nat) (K : Nat) : Prop where
  f0 : ∀ a, G f (G d0 a) = G d0 (G f a)
  f1 : ∀ a, G t (G d0 a) = G d1 (G f a)
  f2 : ∀ a, G f (G d1 a) = G d2 (G f a)
  t0 : ∀ a, G t (G d1 a) = G d0 (G t a)
  t1 : ∀ a, G f (G d2 a) = G d1 (G t a)
  t2 : ∀ a, G t (G d2 a) = G d2 (G t a)
  L0 : G t K = G d0 K
  L1 : G f (G f K) = G d1 K
  L2 : G t (G f K) = G d2 K
  tR : ∀ y, G t y ≤ G d2 y

private theorem carries_of_weak (D : ∀ s, digitSym s → ∀ y, G s y ≤ y)
    (H : AllWeak K G) : Carries G K := by
  have hf := D f (by trivial)
  have ht := D t (by trivial)
  have hz := D d0 (by trivial)
  have ho := D d1 (by trivial)
  have hg := D d2 (by trivial)
  constructor
  · intro y
    have h := H ([f, d0], [d0, f]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := hf y
    have := hz (G f y)
    have := hz y
    have := hf (G d0 y)
    omega
  · intro y
    have h := H ([f, d1], [d0, t]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := hf y
    have := ho (G f y)
    have := hz y
    have := ht (G d0 y)
    omega
  · intro y
    have h := H ([f, d2], [d1, f]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := hf y
    have := hg (G f y)
    have := ho y
    have := hf (G d1 y)
    omega
  · intro y
    have h := H ([t, d0], [d1, t]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := ht y
    have := hz (G t y)
    have := ho y
    have := ht (G d1 y)
    omega
  · intro y
    have h := H ([t, d1], [d2, f]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := ht y
    have := ho (G t y)
    have := hg y
    have := hf (G d2 y)
    omega
  · intro y
    have h := H ([t, d2], [d2, t]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := ht y
    have := hg (G t y)
    have := hg y
    have := ht (G d2 y)
    omega
  · have h := H ([L, d0], [L, t]) (by decide) (0, K)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := hz K
    have := ht K
    omega
  · have h := H ([L, d1], [L, f, f]) (by decide) (0, K)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := ho K
    have := hf K
    have := hf (G f K)
    omega
  · have h := H ([L, d2], [L, f, t]) (by decide) (0, K)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := hg K
    have := hf K
    have := ht (G f K)
    omega
  · intro y
    have h := H ([t, R], [d2, R]) (by decide) (0, y)
    simp only [ev, interp, HW2SixDrops.weak, Nat.zero_add] at h
    have := ht y
    have := hg y
    omega

private theorem ternary (C : Carries G K) (n : Nat) (hn : 0 < n) :
    hidden K G (3*n) = G d0 (hidden K G n) ∧
    hidden K G (3*n+1) = G d1 (hidden K G n) ∧
    hidden K G (3*n+2) = G d2 (hidden K G n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      change hidden K G (2*1+1) = _ ∧ hidden K G (2*(2*1)) = _ ∧ hidden K G (2*(2*1)+1) = _
      simp only [hodd 1 (by decide), heven (2*1) (by decide), hodd (2*1) (by decide), heven 1 (by decide), hone]
      exact ⟨C.L0, C.L1, C.L2⟩
    let m := n / 2
    have hm : 0 < m := by dsimp [m]; omega
    obtain ⟨a,b,c⟩ := ih m (by dsimp [m]; omega) hm
    by_cases e : n = 2*m
    · rw [e, heven m hm]
      constructor
      · rw [show 3*(2*m)=2*(3*m) by omega, heven _ (by omega), a, C.f0]
      constructor
      · rw [show 3*(2*m)+1=2*(3*m)+1 by omega, hodd _ (by omega), a, C.f1]
      · rw [show 3*(2*m)+2=2*(3*m+1) by omega, heven _ (by omega), b, C.f2]
    · have e' : n=2*m+1 := by dsimp [m] at *; omega
      rw [e', hodd m hm]
      constructor
      · rw [show 3*(2*m+1)=2*(3*m+1)+1 by omega, hodd _ (by omega), b, C.t0]
      constructor
      · rw [show 3*(2*m+1)+1=2*(3*m+2) by omega, heven _ (by omega), c, C.t1]
      · rw [show 3*(2*m+1)+2=2*(3*m+2)+1 by omega, hodd _ (by omega), c, C.t2]

theorem numericLaws (D : ∀ s, digitSym s → ∀ y, G s y ≤ y)
    (M : ∀ s, digitSym s → ∀ a b, a ≤ b → G s a ≤ G s b)
    (H : AllWeak K G) :
    CollatzConservedCeiling.Laws (hidden K G) (G f) (G t) (G d0) (G d1) (G d2) := by
  have C := carries_of_weak D H
  refine ⟨heven, hodd, fun n hn => (ternary C n hn).1,
    fun n hn => (ternary C n hn).2.1, fun n hn => (ternary C n hn).2.2,
    D f (by trivial), M t (by trivial), M d2 (by trivial), ?_⟩
  intro n hn
  let m := n / 2
  have hm : 0 < m := by dsimp [m]; omega
  by_cases e : n = 2*m
  · have hs : CollatzConservedCeiling.step n = m := by unfold CollatzConservedCeiling.step; rw [e]; simp
    rw [hs, e, heven _ hm]
    exact D f (by trivial) _
  · have eo : n = 2*m+1 := by dsimp [m] at *; omega
    have hs : CollatzConservedCeiling.step n = 3*m+2 := by
      unfold CollatzConservedCeiling.step
      split <;> omega
    rw [hs, eo, hodd _ hm, (ternary C m hm).2.2]
    exact C.tR _

private theorem conserved_ev_append (K : Nat) (G : Symbol → Nat → Nat)
    (u v : List Symbol) (p : Nat × Nat) :
    ev K G (u ++ v) p = ev K G v (ev K G u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons s u ih => exact ih (interp K G s p)

/-- Digit updates can only remove mass from the hidden coordinate. -/
theorem hidden_le_K {K : Nat} {G : Symbol → Nat → Nat}
    (D : ∀ s, digitSym s → ∀ y, G s y ≤ y) (n : Nat) : hidden K G n ≤ K := by
  by_cases hn : 1 < n
  · rw [hidden, ite_eq_left hn]
    have hrec := hidden_le_K (K := K) D (n / 2)
    split
    · exact Nat.le_trans (D f trivial _) hrec
    · exact Nat.le_trans (D t trivial _) hrec
  · rw [hidden, ite_eq_right hn]
    exact Nat.le_refl _
termination_by n
decreasing_by omega

private theorem conserved_binary_eval {K : Nat} {G : Symbol → Nat → Nat}
    (D : ∀ s, digitSym s → ∀ y, G s y ≤ y) (n x : Nat) :
    ev K G (binaryTail n) (x, K) = (x + (K - hidden K G n), hidden K G n) := by
  by_cases hn : 1 < n
  · have hh : hidden K G n = G (if n % 2 = 0 then f else t) (hidden K G (n / 2)) := by
      rw [hidden, ite_eq_left hn]
    rw [binaryTail, ite_eq_left hn, conserved_ev_append, conserved_binary_eval D (n / 2) x, hh]
    have hrec := hidden_le_K (K := K) D (n / 2)
    split
    · simp only [ev, interp]
      have h := D f trivial (hidden K G (n / 2))
      congr 1
      omega
    · simp only [ev, interp]
      have h := D t trivial (hidden K G (n / 2))
      congr 1
      omega
  · rw [binaryTail, ite_eq_right hn, hidden, ite_eq_right hn]
    simp [ev]
termination_by n
decreasing_by omega

/-- The canonical word records the decrease of hidden mass in its first coordinate. -/
theorem canonical_readout {K : Nat} {G : Symbol → Nat → Nat}
    (D : ∀ s, digitSym s → ∀ y, G s y ≤ y) (n : Nat) (p : Nat × Nat) :
    ev K G (canonicalWord n) p = (p.1 + (K - hidden K G n), 0) := by
  rcases p with ⟨x, y⟩
  change ev K G (binaryTail n ++ [R]) (x, K) = _
  rw [conserved_ev_append, conserved_binary_eval D n x]
  rfl
structure Admissible (K : Nat) (G : Symbol → Nat → Nat) : Prop where
  regressive : ∀ s, digitSym s → ∀ y, G s y ≤ y
  weakMono : ∀ s p q, weak p q → weak (interp K G s p) (interp K G s q)
  strictMono : ∀ s p q, strict p q → strict (interp K G s p) (interp K G s q)
  rulesWeak : AllWeak K G

private theorem monoHidden (A : Admissible K G) (s : Symbol) (hs : digitSym s)
    (a b : Nat) (hab : a ≤ b) : G s a ≤ G s b := by
  have hh := (A.weakMono s (0,a) (0,b) ⟨Nat.le_refl _, hab⟩).2
  cases s <;> first | exact hh | exact False.elim hs

theorem plateau (A : Admissible K G) (n : Nat) (hn : 9 ≤ n) : hidden K G n = hidden K G 6 :=
  CollatzConservedCeiling.plateau (numericLaws A.regressive (monoHidden A) A.rulesWeak) hn

theorem onlySix (A : Admissible K G) {n : Nat} (hn : 0 < n) (p : Nat × Nat)
    (h : strict (ev K G (canonicalWord (HW2SixDrops.shortcut n)) p)
                (ev K G (canonicalWord n) p)) :
    n ∈ [2,4,6,8,10,16] := by
  rw [canonical_readout A.regressive, canonical_readout A.regressive] at h
  have hh := h.1
  change p.1 + (K - hidden K G (HW2SixDrops.shortcut n)) < p.1 + (K-hidden K G n) at hh
  have a := hidden_le_K (K := K) A.regressive (HW2SixDrops.shortcut n)
  have b := hidden_le_K (K := K) A.regressive n
  have c : hidden K G n < hidden K G (HW2SixDrops.shortcut n) := by omega
  have e := CollatzConservedCeiling.strict_only_positive
    (numericLaws A.regressive (monoHidden A) A.rulesWeak) hn c
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using e

private theorem model (s : Symbol) (p : Nat × Nat) :
    interp 5 HW2SixDrops.g s p = HW2SixDrops.I s p := by cases s <;> rfl

private theorem modelEval (w : List Symbol) (p : Nat × Nat) :
    ev 5 HW2SixDrops.g w p = HW2SixDrops.eval w p := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih => simp only [ev, HW2SixDrops.eval, ih, model]

theorem modelAdmissible : Admissible 5 HW2SixDrops.g where
  regressive s _ := HW2SixDrops.gLeInput s
  weakMono s p q h := by simpa only [model] using HW2SixDrops.weakMono s p q h
  strictMono s p q h := by simpa only [model] using HW2SixDrops.strictMono s p q h
  rulesWeak r hr p := by simpa only [modelEval] using HW2SixDrops.weakAll r hr p

/-- Exact possible strict shortcut inputs over all conserved-sum HW interpretations. -/
theorem strict_iff_six (n : Nat) (hn : 0 < n) :
    (∃ K G, Admissible K G ∧ ∀ p,
      strict (ev K G (canonicalWord (HW2SixDrops.shortcut n)) p) (ev K G (canonicalWord n) p))
      ↔ n ∈ [2,4,6,8,10,16] := by
  constructor
  · rintro ⟨K,G,A,h⟩
    exact onlySix A hn (0,0) (h (0,0))
  · intro hn'
    refine ⟨5, HW2SixDrops.g, modelAdmissible, ?_⟩
    intro p
    simpa only [modelEval] using (HW2SixDrops.canonicalStrictIff n p).mpr hn'

end ConservedInterpretations
#print axioms ConservedInterpretations.plateau
#print axioms ConservedInterpretations.strict_iff_six

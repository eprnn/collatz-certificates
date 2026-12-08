/-
  Complete Total-Preorder Classification (RL Barriers + LR/RL Sharp Controls)
  for `collatz-T` (YAH 2023) and YAH §4.5's $500 Open Prize System `H` (`collatz-T-5or7mod8`)

  Pure Lean 4 (zero imports, zero `sorry`), compatible with Lean 4.24.0 and 4.36.0
  (`--trust=0 -DwarningAsError=true`).

  Companion to Fable's `LinearOrderBarrier.lean` (LR total-preorder barriers for
  `f R → R` and `t R → d2 R` on `collatz-T`).

  No well-foundedness, no strict monotonicity, and no inflationarity are assumed:
  `le` is ANY transitive total relation on ANY carrier `α` (e.g. `Nat`, `Int`, `Rat`, `Real`,
  any ordinal, any lexicographic product, or any non-well-founded chain), and each symbol map
  `I s : α → α` is only weakly monotone (`le a b → le (I s a) (I s b)`).

  Summary of kernel-verified results (11 theorems):
  Part 1 — `collatz-T` (11 rules) RL Total-Preorder Barriers (complete 3/3 left-top rules):
    1. `L2_not_strict_RL`: `L d2 → L f t` fails strictness unconditionally at the SINGLE
       reachable value `I R x` (comparing `evalRL [f, t, R] x` vs `evalRL [t, R] x` via
       `L f f t R (9) →²³ L d2 R` and `L t R (3) →¹ L d2 R`).
    2. `L1_not_strict_RL`: `L d1 → L f f` fails strictness unconditionally at the SINGLE
       reachable value `evalRL I [d1, R] x` (same comparison, via `L f f t R →¹⁴ L d1 d1 R` /
       `L f f d1 R →⁹ L f t R` and `L t t R →⁹ L d1 d1 R` / `L f f d1 R →³ L t f t R`).
    3. `L0_not_strict_RL`: `L d0 → L t` fails strictness at `evalRL I [d2, R] x` or
       `evalRL I [d1, R] x` (comparing `evalRL [f, t, R] x` vs `evalRL [t, t, R] x` via
       `L f f t R (9) →⁸ L f t t R (11)` and `L t t R (7) →¹⁹ L f t R (5)`).
    4. `L_rules_not_uniformly_strict_RL`: none of `L d0 → L t`, `L d1 → L f f`, `L d2 → L f t`
       can be uniformly strict in RL on any nonempty total preorder.

  Part 2 — Exact 11/11 Total-Preorder Classification Sharpness Witnesses (`collatz-T`):
    5. `collatzT_sharp_RL_other8_strict`: on `Nat`, `I_f = I_t = 2x+1`, `I_0 = I_1 = I_2 = x+1`,
       `I_L = 0`, `I_R = 10` weakly orients all 11 rules in RL and simultaneously makes ALL 8
       non-`L` rules (`fR, tR, f0, f1, f2, t0, t1, t2`) uniformly strict.
    6. `collatzT_sharp_LR_other9_strict`: on `Nat`, `I_f = I_t = x+1`, `I_0 = I_1 = I_2 = 2x`,
       `I_L = 10`, `I_R = 0` weakly orients all 11 rules in LR and simultaneously makes ALL 9
       non-`R` rules (`f0, f1, f2, t0, t1, t2, L0, L1, L2`) uniformly strict — pairing with
       Fable's LR barrier on `{fR, tR}` for a complete 11/11 LR classification.

  Part 3 — YAH §4.5 $500 Prize System `H` (`collatz-T-5or7mod8`) Complete 11/11 RL Classification:
    7. `H_L1_not_strict_RL`: `L d1 → L f f` fails strictness at `[d2, t, f, f, R](x)` or
       `[t, t, t, R](x)` (via `103 →¹¹ 116` and `52 →⁵ 39`).
    8. `H_L0_not_strict_RL`: `L d0 → L t` fails strictness at `[d2, t, f, f, f, f, R](x)` or
       `[t, t, t, t, R](x)` (via `327 →¹⁴ 368` and `112 →⁶ 84 →⁶ 63 →⁹ 71`).
    9. `H_L2_not_strict_RL`: `L d2 → L f t` fails strictness at `[t, t, f, f, f, f, R](x)` or
       `[f, t, f, f, R](x)` (same `327 → 368` and `112 → 71` pair).
   10. `H_L_rules_not_uniformly_strict_RL`: none of `L d0 → L t`, `L d1 → L f f`, `L d2 → L f t`
       can be uniformly strict in RL for `H` on any nonempty total preorder.
   11. `H_sharp_RL_other8_strict`: the same `Nat` witness weakly orients all 11 rules of `H`
       in RL and simultaneously makes ALL 8 non-`L` rules (`ffR, tttR, f0..t2`) uniformly strict.
-/

namespace CollatzTotalPreorder

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym

/-- YAH 2023 11-rule `collatz-T` rewriting system (same symbol/rule order as `LinearOrderBarrier.lean`). -/
def collatzRules : List (List Sym × List Sym) :=
  [ ([f, R], [R]),
    ([t, R], [d2, R]),
    ([f, d0], [d0, f]),
    ([f, d1], [d0, t]),
    ([f, d2], [d1, f]),
    ([t, d0], [d1, t]),
    ([t, d1], [d2, f]),
    ([t, d2], [d2, t]),
    ([L, d0], [L, t]),
    ([L, d1], [L, f, f]),
    ([L, d2], [L, f, t]) ]

/-- YAH §4.5 11-rule `H` (`collatz-T-5or7mod8`) rewriting system. -/
def collatzHRules : List (List Sym × List Sym) :=
  [ ([f, f, R], [d0, R]),
    ([t, t, t, R], [d2, d2, R]),
    ([f, d0], [d0, f]),
    ([f, d1], [d0, t]),
    ([f, d2], [d1, f]),
    ([t, d0], [d1, t]),
    ([t, d1], [d2, f]),
    ([t, d2], [d2, t]),
    ([L, d0], [L, t]),
    ([L, d1], [L, f, f]),
    ([L, d2], [L, f, t]) ]

/-- Left-to-right composition: `[a, b](x) = b(a(x))`. -/
def evalLR {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => evalLR I ss (I s x)

/-- Right-to-left composition: `[a, b](x) = a(b(x))`. -/
def evalRL {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => I s (evalRL I ss x)

-- ============================================================================
-- GENERIC WEAK-MONOTONE RL DERIVATION ENGINE (ZERO EXTRA AXIOMS)
-- ============================================================================

private theorem evalRL_append {α : Type} (I : Sym → α → α) (u v : List Sym) (x : α) :
    evalRL I (u ++ v) x = evalRL I u (evalRL I v x) := by
  induction u with
  | nil => rfl
  | cons s ss ih =>
    change I s (evalRL I (ss ++ v) x) = I s (evalRL I ss (evalRL I v x))
    rw [ih]

private theorem evalRL_mono {α : Type} (le : α → α → Prop)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (u : List Sym) {a b : α} (h : le a b) :
    le (evalRL I u a) (evalRL I u b) := by
  induction u with
  | nil => exact h
  | cons s ss ih => exact hmono s _ _ ih

private theorem step_evalRL {α : Type} (le : α → α → Prop)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (pre l r suf : List Sym)
    (hrule : ∀ y, le (evalRL I r y) (evalRL I l y)) (x : α) :
    le (evalRL I (pre ++ r ++ suf) x) (evalRL I (pre ++ l ++ suf) x) := by
  rw [List.append_assoc, List.append_assoc, evalRL_append, evalRL_append,
      evalRL_append, evalRL_append]
  exact evalRL_mono le I hmono pre (hrule (evalRL I suf x))

private inductive Derives (rules : List (List Sym × List Sym)) : List Sym → List Sym → Prop where
  | refl (w : List Sym) : Derives rules w w
  | step (pre l r suf u : List Sym) :
      (l, r) ∈ rules →
      Derives rules (pre ++ r ++ suf) u →
      Derives rules (pre ++ l ++ suf) u

private theorem Derives.trans {rules : List (List Sym × List Sym)} {u v w : List Sym}
    (h1 : Derives rules u v) (h2 : Derives rules v w) : Derives rules u w := by
  induction h1 with
  | refl _ => exact h2
  | step pre l r suf _ hmem _ ih => exact Derives.step pre l r suf w hmem (ih h2)

private theorem evalRL_le_of_derives {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    {rules : List (List Sym × List Sym)}
    (hweak : ∀ r ∈ rules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x))
    {u v : List Sym} (hd : Derives rules u v) (x : α) :
    le (evalRL I v x) (evalRL I u x) := by
  induction hd with
  | refl w =>
    rcases total (evalRL I w x) (evalRL I w x) with h | h <;> exact h
  | step pre l r suf w hmem _ ih =>
    exact trans ih (step_evalRL le I hmono pre l r suf (hweak (l, r) hmem) x)

-- Explicit membership witnesses (avoids `decide` / `ofReduceBool`)
private theorem mem0 {α : Type} {a : α} {xs : List α} : a ∈ a :: xs := List.Mem.head xs
private theorem mem1 {α : Type} {a b : α} {xs : List α} : a ∈ b :: a :: xs := List.Mem.tail _ mem0
private theorem mem2 {α : Type} {a b c : α} {xs : List α} : a ∈ b :: c :: a :: xs := List.Mem.tail _ mem1
private theorem mem3 {α : Type} {a b c d : α} {xs : List α} : a ∈ b :: c :: d :: a :: xs := List.Mem.tail _ mem2
private theorem mem4 {α : Type} {a b c d e : α} {xs : List α} : a ∈ b :: c :: d :: e :: a :: xs := List.Mem.tail _ mem3
private theorem mem5 {α : Type} {a b c d e f : α} {xs : List α} : a ∈ b :: c :: d :: e :: f :: a :: xs := List.Mem.tail _ mem4
private theorem mem6 {α : Type} {a b c d e f g : α} {xs : List α} : a ∈ b :: c :: d :: e :: f :: g :: a :: xs := List.Mem.tail _ mem5
private theorem mem7 {α : Type} {a b c d e f g h : α} {xs : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: a :: xs := List.Mem.tail _ mem6
private theorem mem8 {α : Type} {a b c d e f g h i : α} {xs : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: i :: a :: xs := List.Mem.tail _ mem7
private theorem mem9 {α : Type} {a b c d e f g h i j : α} {xs : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: i :: j :: a :: xs := List.Mem.tail _ mem8
private theorem mem10 {α : Type} {a b c d e f g h i j k : α} {xs : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: a :: xs := List.Mem.tail _ mem9

-- ============================================================================
-- PART 1: `collatz-T` RL TOTAL-PREORDER CROSSING CERTIFICATES
-- ============================================================================

-- Derivation segment A1: L f f t R →⁵ L d0 d2 R
private theorem dT_LfftR_to_L02R :
    Derives collatzRules [L, f, f, t, R] [L, d0, d2, R] :=
  Derives.step [L, f, f] [t, R] [d2, R] [] _ mem1 <|
  Derives.step [L, f] [f, d2] [d1, f] [R] _ mem4 <|
  Derives.step [L, f, d1] [f, R] [R] [] _ mem0 <|
  Derives.step [L] [f, d1] [d0, t] [R] _ mem3 <|
  Derives.step [L, d0] [t, R] [d2, R] [] _ mem1 <|
  Derives.refl _

-- Derivation segment A2: L t d2 R →² L f t t R
private theorem dT_Lt2R_to_LfttR :
    Derives collatzRules [L, t, d2, R] [L, f, t, t, R] :=
  Derives.step [L] [t, d2] [d2, t] [R] _ mem7 <|
  Derives.step [] [L, d2] [L, f, t] [t, R] _ mem10 <|
  Derives.refl _

-- Derivation segment A3: L t d2 R →⁸ L d1 d1 R
private theorem dT_Lt2R_to_L11R :
    Derives collatzRules [L, t, d2, R] [L, d1, d1, R] :=
  Derives.step [L] [t, d2] [d2, t] [R] _ mem7 <|
  Derives.step [L, d2] [t, R] [d2, R] [] _ mem1 <|
  Derives.step [] [L, d2] [L, f, t] [d2, R] _ mem10 <|
  Derives.step [L, f] [t, d2] [d2, t] [R] _ mem7 <|
  Derives.step [L, f, d2] [t, R] [d2, R] [] _ mem1 <|
  Derives.step [L] [f, d2] [d1, f] [d2, R] _ mem4 <|
  Derives.step [L, d1] [f, d2] [d1, f] [R] _ mem4 <|
  Derives.step [L, d1, d1] [f, R] [R] [] _ mem0 <|
  Derives.refl _

-- Derivation segment A4: L f f d1 R →⁵ L d0 d1 R
private theorem dT_Lff1R_to_L01R :
    Derives collatzRules [L, f, f, d1, R] [L, d0, d1, R] :=
  Derives.step [L, f] [f, d1] [d0, t] [R] _ mem3 <|
  Derives.step [L, f, d0] [t, R] [d2, R] [] _ mem1 <|
  Derives.step [L] [f, d0] [d0, f] [d2, R] _ mem2 <|
  Derives.step [L, d0] [f, d2] [d1, f] [R] _ mem4 <|
  Derives.step [L, d0, d1] [f, R] [R] [] _ mem0 <|
  Derives.refl _

-- Derivation segment A5: L t d1 R →² L d2 R
private theorem dT_Lt1R_to_L2R :
    Derives collatzRules [L, t, d1, R] [L, d2, R] :=
  Derives.step [L] [t, d1] [d2, f] [R] _ mem6 <|
  Derives.step [L, d2] [f, R] [R] [] _ mem0 <|
  Derives.refl _

-- Derivation segment A6: L t d1 R →³ L f t R
private theorem dT_Lt1R_to_LftR :
    Derives collatzRules [L, t, d1, R] [L, f, t, R] :=
  dT_Lt1R_to_L2R.trans (Derives.step [] [L, d2] [L, f, t] [R] _ mem10 (Derives.refl _))

-- Derivation segment A7: L f f d1 R →³ L t f t R
private theorem dT_Lff1R_to_LtftR :
    Derives collatzRules [L, f, f, d1, R] [L, t, f, t, R] :=
  Derives.step [L, f] [f, d1] [d0, t] [R] _ mem3 <|
  Derives.step [L] [f, d0] [d0, f] [t, R] _ mem2 <|
  Derives.step [] [L, d0] [L, t] [f, t, R] _ mem8 <|
  Derives.refl _

-- Composed `collatz-T` derivations:
private theorem dT_LfftR_to_L11R :
    Derives collatzRules [L, f, f, t, R] [L, d1, d1, R] :=
  dT_LfftR_to_L02R.trans <|
  (Derives.step [] [L, d0] [L, t] [d2, R] _ mem8 (Derives.refl _)).trans dT_Lt2R_to_L11R

private theorem dT_Lff1R_to_L2R :
    Derives collatzRules [L, f, f, d1, R] [L, d2, R] :=
  dT_Lff1R_to_L01R.trans <|
  (Derives.step [] [L, d0] [L, t] [d1, R] _ mem8 (Derives.refl _)).trans dT_Lt1R_to_L2R

private theorem dT_Lff1R_to_LftR :
    Derives collatzRules [L, f, f, d1, R] [L, f, t, R] :=
  dT_Lff1R_to_L2R.trans (Derives.step [] [L, d2] [L, f, t] [R] _ mem10 (Derives.refl _))

private theorem dT_LfftR_to_L2R :
    Derives collatzRules [L, f, f, t, R] [L, d2, R] :=
  dT_LfftR_to_L11R.trans <|
  (Derives.step [] [L, d1] [L, f, f] [d1, R] _ mem9 (Derives.refl _)).trans dT_Lff1R_to_L2R

private theorem dT_LtR_to_L2R :
    Derives collatzRules [L, t, R] [L, d2, R] :=
  Derives.step [L] [t, R] [d2, R] [] _ mem1 (Derives.refl _)

private theorem dT_LttR_to_L11R :
    Derives collatzRules [L, t, t, R] [L, d1, d1, R] :=
  (Derives.step [L, t] [t, R] [d2, R] [] _ mem1 (Derives.refl _)).trans dT_Lt2R_to_L11R

private theorem dT_LttR_to_L01R :
    Derives collatzRules [L, t, t, R] [L, d0, d1, R] :=
  dT_LttR_to_L11R.trans <|
  (Derives.step [] [L, d1] [L, f, f] [d1, R] _ mem9 (Derives.refl _)).trans dT_Lff1R_to_L01R

/-- Theorem 1 (`collatz-T`, RL, single-point collapse of `L d2 → L f t`):
    Over ANY total preorder with weakly monotone symbol maps and all 11 rules weakly oriented
    in RL, `L d2 → L f t` fails strictness unconditionally at the SINGLE reachable point `I R x`. -/
theorem L2_not_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    le (evalRL I [L, d2] (I R x)) (evalRL I [L, f, t] (I R x)) := by
  have h1 : le (evalRL I [L, d2, R] x) (evalRL I [L, f, f, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_LfftR_to_L2R x
  have h2 : le (evalRL I [L, d2, R] x) (evalRL I [L, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_LtR_to_L2R x
  rcases total (evalRL I [f, t, R] x) (evalRL I [t, R] x) with hc | hc
  · have hm : le (evalRL I [L, f, f, t, R] x) (evalRL I [L, f, t, R] x) :=
      hmono L _ _ (hmono f _ _ hc)
    exact trans h1 hm
  · have hm : le (evalRL I [L, t, R] x) (evalRL I [L, f, t, R] x) :=
      hmono L _ _ hc
    exact trans h2 hm

/-- Theorem 2 (`collatz-T`, RL, single-point collapse of `L d1 → L f f`):
    Over ANY total preorder with weakly monotone symbol maps and all 11 rules weakly oriented
    in RL, `L d1 → L f f` fails strictness unconditionally at the SINGLE reachable point
    `evalRL I [d1, R] x`. -/
theorem L1_not_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    le (evalRL I [L, d1] (evalRL I [d1, R] x)) (evalRL I [L, f, f] (evalRL I [d1, R] x)) := by
  have hA1 : le (evalRL I [L, d1, d1, R] x) (evalRL I [L, f, f, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_LfftR_to_L11R x
  have hA2 : le (evalRL I [L, f, t, R] x) (evalRL I [L, f, f, d1, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_Lff1R_to_LftR x
  have hB1 : le (evalRL I [L, d1, d1, R] x) (evalRL I [L, t, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_LttR_to_L11R x
  have hB2 : le (evalRL I [L, t, f, t, R] x) (evalRL I [L, f, f, d1, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_Lff1R_to_LtftR x
  rcases total (evalRL I [f, t, R] x) (evalRL I [t, R] x) with hc | hc
  · have hm : le (evalRL I [L, f, f, t, R] x) (evalRL I [L, f, t, R] x) :=
      hmono L _ _ (hmono f _ _ hc)
    exact trans hA1 (trans hm hA2)
  · have hm : le (evalRL I [L, t, t, R] x) (evalRL I [L, t, f, t, R] x) :=
      hmono L _ _ (hmono t _ _ hc)
    exact trans hB1 (trans hm hB2)

/-- Theorem 3 (`collatz-T`, RL, 2-point collapse of `L d0 → L t`):
    Over ANY total preorder with weakly monotone symbol maps and all 11 rules weakly oriented
    in RL, `L d0 → L t` fails strictness at `evalRL I [d2, R] x` or `evalRL I [d1, R] x`. -/
theorem L0_not_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    le (evalRL I [L, d0] (evalRL I [d2, R] x)) (evalRL I [L, t] (evalRL I [d2, R] x)) ∨
    le (evalRL I [L, d0] (evalRL I [d1, R] x)) (evalRL I [L, t] (evalRL I [d1, R] x)) := by
  have hA1 : le (evalRL I [L, d0, d2, R] x) (evalRL I [L, f, f, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_LfftR_to_L02R x
  have hA2 : le (evalRL I [L, f, t, t, R] x) (evalRL I [L, t, d2, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_Lt2R_to_LfttR x
  have hB1 : le (evalRL I [L, d0, d1, R] x) (evalRL I [L, t, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_LttR_to_L01R x
  have hB2 : le (evalRL I [L, f, t, R] x) (evalRL I [L, t, d1, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dT_Lt1R_to_LftR x
  rcases total (evalRL I [f, t, R] x) (evalRL I [t, t, R] x) with hc | hc
  · left
    have hm : le (evalRL I [L, f, f, t, R] x) (evalRL I [L, f, t, t, R] x) :=
      hmono L _ _ (hmono f _ _ hc)
    exact trans hA1 (trans hm hA2)
  · right
    have hm : le (evalRL I [L, t, t, R] x) (evalRL I [L, f, t, R] x) :=
      hmono L _ _ hc
    exact trans hB1 (trans hm hB2)

/-- Theorem 4 (`collatz-T`, RL): No left-top rule (`L d0 → L t`, `L d1 → L f f`, `L d2 → L f t`)
    can be uniformly strict in RL on any nonempty total preorder. -/
theorem L_rules_not_uniformly_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    (¬ ∀ y, ¬ le (evalRL I [L, d0] y) (evalRL I [L, t] y)) ∧
    (¬ ∀ y, ¬ le (evalRL I [L, d1] y) (evalRL I [L, f, f] y)) ∧
    (¬ ∀ y, ¬ le (evalRL I [L, d2] y) (evalRL I [L, f, t] y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    rcases L0_not_strict_RL le trans total I hmono hweak x with h | h
    · exact hs _ h
    · exact hs _ h
  · intro hs
    exact hs _ (L1_not_strict_RL le trans total I hmono hweak x)
  · intro hs
    exact hs _ (L2_not_strict_RL le trans total I hmono hweak x)

-- ============================================================================
-- PART 2: EXACT 11/11 CLASSIFICATION SHARPNESS WITNESSES (`collatz-T`)
-- ============================================================================

def sharpRL_I : Sym → Nat → Nat
  | f,  x => 2 * x + 1
  | t,  x => 2 * x + 1
  | d0, x => x + 1
  | d1, x => x + 1
  | d2, x => x + 1
  | L,  _ => 0
  | R,  _ => 10

/-- Theorem 5 (`collatz-T`, RL sharpness control):
    On `(Nat, ≤)`, `sharpRL_I` is weakly monotone, weakly orients all 11 rules of `collatz-T`
    in RL, AND simultaneously makes ALL 8 non-`L` rules uniformly strict (`evalRL rhs x < evalRL lhs x`).
    Combined with Theorem 4, `{L d0 → L t, L d1 → L f f, L d2 → L f t}` is the EXACT set of
    total-preorder-blocked rules of `collatz-T` in RL. -/
theorem collatzT_sharp_RL_other8_strict :
    (∀ s a b, a ≤ b → sharpRL_I s a ≤ sharpRL_I s b) ∧
    (∀ r ∈ collatzRules, ∀ x, evalRL sharpRL_I r.2 x ≤ evalRL sharpRL_I r.1 x) ∧
    (∀ r ∈ ([ ([f, R], [R]), ([t, R], [d2, R]),
              ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
              ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]) ] : List (List Sym × List Sym)),
       ∀ x, evalRL sharpRL_I r.2 x < evalRL sharpRL_I r.1 x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s a b h; cases s <;> simp only [sharpRL_I] <;> omega
  · intro r hr x
    simp only [collatzRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalRL, sharpRL_I] <;> omega
  · intro r hr x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalRL, sharpRL_I] <;> omega

def sharpLR_I : Sym → Nat → Nat
  | f,  x => x + 1
  | t,  x => x + 1
  | d0, x => 2 * x
  | d1, x => 2 * x
  | d2, x => 2 * x
  | L,  _ => 10
  | R,  _ => 0

/-- Theorem 6 (`collatz-T`, LR sharpness control):
    On `(Nat, ≤)`, `sharpLR_I` is weakly monotone, weakly orients all 11 rules of `collatz-T`
    in LR, AND simultaneously makes ALL 9 non-`R` rules uniformly strict (`evalLR rhs x < evalLR lhs x`).
    Combined with Fable's `LinearOrderBarrier.lean`, `{f R → R, t R → d2 R}` is the EXACT set
    of total-preorder-blocked rules of `collatz-T` in LR. -/
theorem collatzT_sharp_LR_other9_strict :
    (∀ s a b, a ≤ b → sharpLR_I s a ≤ sharpLR_I s b) ∧
    (∀ r ∈ collatzRules, ∀ x, evalLR sharpLR_I r.2 x ≤ evalLR sharpLR_I r.1 x) ∧
    (∀ r ∈ ([ ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
              ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
              ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t]) ] : List (List Sym × List Sym)),
       ∀ x, evalLR sharpLR_I r.2 x < evalLR sharpLR_I r.1 x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s a b h; cases s <;> simp only [sharpLR_I] <;> omega
  · intro r hr x
    simp only [collatzRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, sharpLR_I] <;> omega
  · intro r hr x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, sharpLR_I] <;> omega

-- ============================================================================
-- PART 3: YAH §4.5 $500 PRIZE SYSTEM `H` (`collatz-T-5or7mod8`) RL BARRIERS
-- ============================================================================

-- Pair 1 (`H` crossing for `L d1 → L f f`):
--   103 = [L, t] ++ [f, f, t, t, t, R] →¹¹ [L, t] ++ [t, f, t, f, f, R] = 116
--    52 = [L]    ++ [t, f, t, f, f, R] →⁵  [L]    ++ [f, f, t, t, t, R] =  39

private theorem dH_103_pre :
    Derives collatzHRules [L, t, f, f, t, t, t, R] [L, d1, d2, t, f, f, R] :=
  Derives.step [L, t, f, f] [t, t, t, R] [d2, d2, R] [] _ mem1 <|
  Derives.step [L, t, f] [f, d2] [d1, f] [d2, R] _ mem4 <|
  Derives.step [L, t] [f, d1] [d0, t] [f, d2, R] _ mem3 <|
  Derives.step [L, t, d0, t] [f, d2] [d1, f] [R] _ mem4 <|
  Derives.step [L] [t, d0] [d1, t] [t, d1, f, R] _ mem5 <|
  Derives.step [L, d1, t] [t, d1] [d2, f] [f, R] _ mem6 <|
  Derives.step [L, d1] [t, d2] [d2, t] [f, f, R] _ mem7 <|
  Derives.refl _

private theorem dH_103_post :
    Derives collatzHRules [L, f, f, d2, t, f, f, R] [L, t, t, f, t, f, f, R] :=
  Derives.step [L, f] [f, d2] [d1, f] [t, f, f, R] _ mem4 <|
  Derives.step [L] [f, d1] [d0, t] [f, t, f, f, R] _ mem3 <|
  Derives.step [] [L, d0] [L, t] [t, f, t, f, f, R] _ mem8 <|
  Derives.refl _

private theorem dH_52_pre :
    Derives collatzHRules [L, t, f, t, f, f, R] [L, d1, t, t, t, R] :=
  Derives.step [L, t, f, t] [f, f, R] [d0, R] [] _ mem0 <|
  Derives.step [L, t, f] [t, d0] [d1, t] [R] _ mem5 <|
  Derives.step [L, t] [f, d1] [d0, t] [t, R] _ mem3 <|
  Derives.step [L] [t, d0] [d1, t] [t, t, R] _ mem5 <|
  Derives.refl _

/-- Theorem 7 (`H` = `collatz-T-5or7mod8`, RL):
    Over ANY total preorder with weakly monotone symbol maps and all 11 rules of `H` weakly
    oriented in RL, `L d1 → L f f` fails strictness at `[d2, t, f, f, R](x)` or `[t, t, t, R](x)`. -/
theorem H_L1_not_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzHRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    le (evalRL I [L, d1] (evalRL I [d2, t, f, f, R] x))
       (evalRL I [L, f, f] (evalRL I [d2, t, f, f, R] x)) ∨
    le (evalRL I [L, d1] (evalRL I [t, t, t, R] x))
       (evalRL I [L, f, f] (evalRL I [t, t, t, R] x)) := by
  have h1a : le (evalRL I [L, d1, d2, t, f, f, R] x) (evalRL I [L, t, f, f, t, t, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_103_pre x
  have h1b : le (evalRL I [L, t, t, f, t, f, f, R] x) (evalRL I [L, f, f, d2, t, f, f, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_103_post x
  have h2a : le (evalRL I [L, d1, t, t, t, R] x) (evalRL I [L, t, f, t, f, f, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_52_pre x
  rcases total (evalRL I [f, f, t, t, t, R] x) (evalRL I [t, f, t, f, f, R] x) with hc | hc
  · left
    have hm : le (evalRL I [L, t, f, f, t, t, t, R] x) (evalRL I [L, t, t, f, t, f, f, R] x) :=
      hmono L _ _ (hmono t _ _ hc)
    exact trans h1a (trans hm h1b)
  · right
    have hm : le (evalRL I [L, t, f, t, f, f, R] x) (evalRL I [L, f, f, t, t, t, R] x) :=
      hmono L _ _ hc
    exact trans h2a hm

-- Pair 2 (`H` crossing for BOTH `L d0 → L t` AND `L d2 → L f t`):
--   327 = [L, f, t] ++ [f, f, f, t, t, t, R] →¹⁴ [L, f, t] ++ [t, t, f, f, f, f, R] = 368
--   112 = [L]       ++ [t, t, f, f, f, f, R] →²¹ [L]       ++ [f, f, f, t, t, t, R] =  71

private theorem dH_327_to_L0 :
    Derives collatzHRules [L, f, t, f, f, f, t, t, t, R] [L, d0, d2, t, f, f, f, f, R] :=
  Derives.step [L, f, t, f, f, f] [t, t, t, R] [d2, d2, R] [] _ mem1 <|
  Derives.step [L, f, t, f, f] [f, d2] [d1, f] [d2, R] _ mem4 <|
  Derives.step [L, f, t, f] [f, d1] [d0, t] [f, d2, R] _ mem3 <|
  Derives.step [L, f, t] [f, d0] [d0, f] [t, f, d2, R] _ mem2 <|
  Derives.step [L, f, t, d0, f, t] [f, d2] [d1, f] [R] _ mem4 <|
  Derives.step [L, f] [t, d0] [d1, t] [f, t, d1, f, R] _ mem5 <|
  Derives.step [L] [f, d1] [d0, t] [t, f, t, d1, f, R] _ mem3 <|
  Derives.step [L, d0, t, t, f] [t, d1] [d2, f] [f, R] _ mem6 <|
  Derives.step [L, d0, t, t] [f, d2] [d1, f] [f, f, R] _ mem4 <|
  Derives.step [L, d0, t] [t, d1] [d2, f] [f, f, f, R] _ mem6 <|
  Derives.step [L, d0] [t, d2] [d2, t] [f, f, f, f, R] _ mem7 <|
  Derives.refl _

private theorem dH_327_L0_to_L2 :
    Derives collatzHRules [L, t, d2, t, f, f, f, f, R] [L, d2, t, t, f, f, f, f, R] :=
  Derives.step [L] [t, d2] [d2, t] [t, f, f, f, f, R] _ mem7 <|
  Derives.refl _

private theorem dH_327_to_L2 :
    Derives collatzHRules [L, f, t, f, f, f, t, t, t, R] [L, d2, t, t, f, f, f, f, R] :=
  dH_327_to_L0.trans <|
  (Derives.step [] [L, d0] [L, t] [d2, t, f, f, f, f, R] _ mem8 (Derives.refl _)).trans
    dH_327_L0_to_L2

private theorem dH_327_after_L0 :
    Derives collatzHRules [L, t, d2, t, f, f, f, f, R] [L, f, t, t, t, f, f, f, f, R] :=
  dH_327_L0_to_L2.trans <|
  Derives.step [] [L, d2] [L, f, t] [t, t, f, f, f, f, R] _ mem10 (Derives.refl _)

private theorem dH_112_to_L2 :
    Derives collatzHRules [L, t, t, f, f, f, f, R] [L, d2, f, t, f, f, R] :=
  Derives.step [L, t, t, f, f] [f, f, R] [d0, R] [] _ mem0 <|
  Derives.step [L, t, t, f] [f, d0] [d0, f] [R] _ mem2 <|
  Derives.step [L, t, t] [f, d0] [d0, f] [f, R] _ mem2 <|
  Derives.step [L, t] [t, d0] [d1, t] [f, f, R] _ mem5 <|
  Derives.step [L] [t, d1] [d2, f] [t, f, f, R] _ mem6 <|
  Derives.refl _

private theorem dH_84_to_L0 :
    Derives collatzHRules [L, f, t, f, t, f, f, R] [L, d0, t, t, t, t, R] :=
  Derives.step [L, f, t, f, t] [f, f, R] [d0, R] [] _ mem0 <|
  Derives.step [L, f, t, f] [t, d0] [d1, t] [R] _ mem5 <|
  Derives.step [L, f, t] [f, d1] [d0, t] [t, R] _ mem3 <|
  Derives.step [L, f] [t, d0] [d1, t] [t, t, R] _ mem5 <|
  Derives.step [L] [f, d1] [d0, t] [t, t, t, R] _ mem3 <|
  Derives.refl _

private theorem dH_63_to_71 :
    Derives collatzHRules [L, t, t, t, t, t, R] [L, f, f, f, t, t, t, R] :=
  Derives.step [L, t, t] [t, t, t, R] [d2, d2, R] [] _ mem1 <|
  Derives.step [L, t] [t, d2] [d2, t] [d2, R] _ mem7 <|
  Derives.step [L] [t, d2] [d2, t] [t, d2, R] _ mem7 <|
  Derives.step [L, d2, t] [t, d2] [d2, t] [R] _ mem7 <|
  Derives.step [L, d2] [t, d2] [d2, t] [t, R] _ mem7 <|
  Derives.step [] [L, d2] [L, f, t] [d2, t, t, R] _ mem10 <|
  Derives.step [L, f] [t, d2] [d2, t] [t, t, R] _ mem7 <|
  Derives.step [L] [f, d2] [d1, f] [t, t, t, R] _ mem4 <|
  Derives.step [] [L, d1] [L, f, f] [f, t, t, t, R] _ mem9 <|
  Derives.refl _

private theorem dH_112_to_L0 :
    Derives collatzHRules [L, t, t, f, f, f, f, R] [L, d0, t, t, t, t, R] :=
  dH_112_to_L2.trans <|
  (Derives.step [] [L, d2] [L, f, t] [f, t, f, f, R] _ mem10 (Derives.refl _)).trans dH_84_to_L0

private theorem dH_84_to_71 :
    Derives collatzHRules [L, f, t, f, t, f, f, R] [L, f, f, f, t, t, t, R] :=
  dH_84_to_L0.trans <|
  (Derives.step [] [L, d0] [L, t] [t, t, t, t, R] _ mem8 (Derives.refl _)).trans dH_63_to_71

/-- Theorem 8 (`H` = `collatz-T-5or7mod8`, RL):
    Over ANY total preorder with weakly monotone symbol maps and all 11 rules of `H` weakly
    oriented in RL, `L d0 → L t` fails strictness at `[d2, t, f, f, f, f, R](x)` or
    `[t, t, t, t, R](x)`. -/
theorem H_L0_not_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzHRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    le (evalRL I [L, d0] (evalRL I [d2, t, f, f, f, f, R] x))
       (evalRL I [L, t] (evalRL I [d2, t, f, f, f, f, R] x)) ∨
    le (evalRL I [L, d0] (evalRL I [t, t, t, t, R] x))
       (evalRL I [L, t] (evalRL I [t, t, t, t, R] x)) := by
  have h1a : le (evalRL I [L, d0, d2, t, f, f, f, f, R] x)
                (evalRL I [L, f, t, f, f, f, t, t, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_327_to_L0 x
  have h1b : le (evalRL I [L, f, t, t, t, f, f, f, f, R] x)
                (evalRL I [L, t, d2, t, f, f, f, f, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_327_after_L0 x
  have h2a : le (evalRL I [L, d0, t, t, t, t, R] x)
                (evalRL I [L, t, t, f, f, f, f, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_112_to_L0 x
  have h2b : le (evalRL I [L, f, f, f, t, t, t, R] x)
                (evalRL I [L, t, t, t, t, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_63_to_71 x
  rcases total (evalRL I [f, f, f, t, t, t, R] x) (evalRL I [t, t, f, f, f, f, R] x) with hc | hc
  · left
    have hm : le (evalRL I [L, f, t, f, f, f, t, t, t, R] x)
                 (evalRL I [L, f, t, t, t, f, f, f, f, R] x) :=
      hmono L _ _ (hmono f _ _ (hmono t _ _ hc))
    exact trans h1a (trans hm h1b)
  · right
    have hm : le (evalRL I [L, t, t, f, f, f, f, R] x)
                 (evalRL I [L, f, f, f, t, t, t, R] x) :=
      hmono L _ _ hc
    exact trans h2a (trans hm h2b)

/-- Theorem 9 (`H` = `collatz-T-5or7mod8`, RL):
    Over ANY total preorder with weakly monotone symbol maps and all 11 rules of `H` weakly
    oriented in RL, `L d2 → L f t` fails strictness at `[t, t, f, f, f, f, R](x)` or
    `[f, t, f, f, R](x)`. -/
theorem H_L2_not_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzHRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    le (evalRL I [L, d2] (evalRL I [t, t, f, f, f, f, R] x))
       (evalRL I [L, f, t] (evalRL I [t, t, f, f, f, f, R] x)) ∨
    le (evalRL I [L, d2] (evalRL I [f, t, f, f, R] x))
       (evalRL I [L, f, t] (evalRL I [f, t, f, f, R] x)) := by
  have h1a : le (evalRL I [L, d2, t, t, f, f, f, f, R] x)
                (evalRL I [L, f, t, f, f, f, t, t, t, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_327_to_L2 x
  have h2a : le (evalRL I [L, d2, f, t, f, f, R] x)
                (evalRL I [L, t, t, f, f, f, f, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_112_to_L2 x
  have h2b : le (evalRL I [L, f, f, f, t, t, t, R] x)
                (evalRL I [L, f, t, f, t, f, f, R] x) :=
    evalRL_le_of_derives le trans total I hmono hweak dH_84_to_71 x
  rcases total (evalRL I [f, f, f, t, t, t, R] x) (evalRL I [t, t, f, f, f, f, R] x) with hc | hc
  · left
    have hm : le (evalRL I [L, f, t, f, f, f, t, t, t, R] x)
                 (evalRL I [L, f, t, t, t, f, f, f, f, R] x) :=
      hmono L _ _ (hmono f _ _ (hmono t _ _ hc))
    exact trans h1a hm
  · right
    have hm : le (evalRL I [L, t, t, f, f, f, f, R] x)
                 (evalRL I [L, f, f, f, t, t, t, R] x) :=
      hmono L _ _ hc
    exact trans h2a (trans hm h2b)

/-- Theorem 10 (`H` = `collatz-T-5or7mod8`, RL): No left-top rule (`L d0 → L t`, `L d1 → L f f`,
    `L d2 → L f t`) can be uniformly strict in RL on any nonempty total preorder. -/
theorem H_L_rules_not_uniformly_strict_RL {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzHRules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    (¬ ∀ y, ¬ le (evalRL I [L, d0] y) (evalRL I [L, t] y)) ∧
    (¬ ∀ y, ¬ le (evalRL I [L, d1] y) (evalRL I [L, f, f] y)) ∧
    (¬ ∀ y, ¬ le (evalRL I [L, d2] y) (evalRL I [L, f, t] y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    rcases H_L0_not_strict_RL le trans total I hmono hweak x with h | h <;> exact hs _ h
  · intro hs
    rcases H_L1_not_strict_RL le trans total I hmono hweak x with h | h <;> exact hs _ h
  · intro hs
    rcases H_L2_not_strict_RL le trans total I hmono hweak x with h | h <;> exact hs _ h

/-- Theorem 11 (`H` = `collatz-T-5or7mod8`, RL sharpness control):
    On `(Nat, ≤)`, `sharpRL_I` is weakly monotone, weakly orients all 11 rules of `H` in RL,
    AND simultaneously makes ALL 8 non-`L` rules (`ffR, tttR, f0..t2`) uniformly strict.
    Combined with Theorem 10, `{L d0 → L t, L d1 → L f f, L d2 → L f t}` is the EXACT set of
    total-preorder-blocked rules of `H` in RL. -/
theorem H_sharp_RL_other8_strict :
    (∀ s a b, a ≤ b → sharpRL_I s a ≤ sharpRL_I s b) ∧
    (∀ r ∈ collatzHRules, ∀ x, evalRL sharpRL_I r.2 x ≤ evalRL sharpRL_I r.1 x) ∧
    (∀ r ∈ ([ ([f, f, R], [d0, R]), ([t, t, t, R], [d2, d2, R]),
              ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
              ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]) ] : List (List Sym × List Sym)),
       ∀ x, evalRL sharpRL_I r.2 x < evalRL sharpRL_I r.1 x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s a b h; cases s <;> simp only [sharpRL_I] <;> omega
  · intro r hr x
    simp only [collatzHRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalRL, sharpRL_I] <;> omega
  · intro r hr x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalRL, sharpRL_I] <;> omega

-- Axiom Audit
#print axioms L2_not_strict_RL
#print axioms L1_not_strict_RL
#print axioms L0_not_strict_RL
#print axioms L_rules_not_uniformly_strict_RL
#print axioms collatzT_sharp_RL_other8_strict
#print axioms collatzT_sharp_LR_other9_strict
#print axioms H_L1_not_strict_RL
#print axioms H_L0_not_strict_RL
#print axioms H_L2_not_strict_RL
#print axioms H_L_rules_not_uniformly_strict_RL
#print axioms H_sharp_RL_other8_strict

end CollatzTotalPreorder

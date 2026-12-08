namespace NeonOrbit

/- Gemini Neon’s two-coordinate Hofbauer–Waldmann interpretations for Collatz-T.
   Power-of-two and branch witnesses depend on a finite saturation cap N.
   The soundness lemmas use a uniformly strict rule comparison. -/

namespace NeonHW2

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym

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

def evalLR {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => evalLR I ss (I s x)

def evalRL {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => I s (evalRL I ss x)

theorem evalLR_append {α : Type} (I : Sym → α → α) (u v : List Sym) (x : α) :
    evalLR I (u ++ v) x = evalLR I v (evalLR I u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons s us ih => exact ih (I s x)

theorem evalRL_append {α : Type} (I : Sym → α → α) (u v : List Sym) (x : α) :
    evalRL I (u ++ v) x = evalRL I u (evalRL I v x) := by
  induction u with
  | nil => rfl
  | cons s us ih => exact congrArg (I s) ih

def hwLe (p q : Nat × Nat) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2

def hwLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∧ p.2 ≤ q.2

def WeakMonoHW (g : Nat × Nat → Nat × Nat) : Prop :=
  ∀ p q, hwLe p q → hwLe (g p) (g q)

def StrictMonoHW (g : Nat × Nat → Nat × Nat) : Prop :=
  ∀ p q, hwLt p q → hwLt (g p) (g q)

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 1: Arbitrary-Length Power-of-Two & Odd-to-Power-of-Two Family (LR)
-- ═══════════════════════════════════════════════════════════════════════════

def hwPow2LR (N : Nat) : Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, _) => (x, 0)
  | f,  (x, y) => (x, min (y + 1) N)
  | t,  (x, _) => (x, N)
  | d0, (x, _) => (x, N)
  | d1, (x, _) => (x, N)
  | d2, (x, _) => (x, N)
  | R,  (x, y) => (x + min y N, 0)

theorem hwPow2LR_valid (N : Nat) :
    (∀ s, WeakMonoHW (hwPow2LR N s)) ∧
    (∀ s, StrictMonoHW (hwPow2LR N s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalLR (hwPow2LR N) r.2 p) (evalLR (hwPow2LR N) r.1 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> simp only [hwPow2LR, hwLe] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> simp only [hwPow2LR, hwLt] <;> omega
  · intro r hr ⟨x, y⟩
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwPow2LR, hwLe] <;> omega

private theorem hwPow2LR_rep_f (N k x y : Nat) (hy : y ≤ N) :
    evalLR (hwPow2LR N) (List.replicate k f) (x, y) = (x, min (y + k) N) := by
  induction k generalizing y with
  | zero =>
    simp only [List.replicate, evalLR, Nat.add_zero]
    exact Prod.ext rfl (Nat.min_eq_left hy).symm
  | succ k ih =>
    simp only [List.replicate, evalLR, hwPow2LR]
    have hle : min (y + 1) N ≤ N := Nat.min_le_right _ _
    rw [ih (min (y + 1) N) hle]
    exact Prod.ext rfl (by omega)

theorem hwPow2LR_eval_pow2 (N k : Nat) (p : Nat × Nat) :
    evalLR (hwPow2LR N) (L :: (List.replicate k f ++ [R])) p = (p.1 + min k N, 0) := by
  rcases p with ⟨x, y⟩
  simp only [evalLR, hwPow2LR]
  rw [evalLR_append, hwPow2LR_rep_f N k x 0 (Nat.zero_le N)]
  simp only [evalLR, hwPow2LR, Nat.zero_add]
  exact Prod.ext (by omega) rfl

theorem hwPow2LR_strict_pow2_chain (N k : Nat) (hk : k < N) (p : Nat × Nat) :
    hwLt (evalLR (hwPow2LR N) (L :: (List.replicate k f ++ [R])) p)
         (evalLR (hwPow2LR N) (L :: (List.replicate (k + 1) f ++ [R])) p) := by
  rw [hwPow2LR_eval_pow2, hwPow2LR_eval_pow2]
  simp only [hwLt]
  omega

/-- Concrete odd-to-power-of-two drops: `5 → 8` (at N = 4) and `21 → 32` (at N = 6). -/
theorem hwPow2LR_strict_5_to_8 (p : Nat × Nat) :
    hwLt (evalLR (hwPow2LR 4) [L, f, f, f, R] p)
         (evalLR (hwPow2LR 4) [L, f, t, R] p) := by
  rcases p with ⟨x, y⟩
  simp only [evalLR, hwPow2LR, hwLt]
  omega

theorem hwPow2LR_strict_21_to_32 (p : Nat × Nat) :
    hwLt (evalLR (hwPow2LR 6) [L, f, f, f, f, f, R] p)
         (evalLR (hwPow2LR 6) [L, f, t, f, t, R] p) := by
  rcases p with ⟨x, y⟩
  simp only [evalLR, hwPow2LR, hwLt]
  omega

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 2: Exact Dual Arbitrary-Length Power-of-Two Family (RL)
-- ═══════════════════════════════════════════════════════════════════════════

def hwPow2RL (N : Nat) : Sym → (Nat × Nat) → (Nat × Nat)
  | R,  (x, _) => (x, 0)
  | f,  (x, y) => (x, min (y + 1) N)
  | t,  (x, _) => (x, N)
  | d0, (x, _) => (x, N)
  | d1, (x, _) => (x, N)
  | d2, (x, _) => (x, N)
  | L,  (x, y) => (x + min y N, 0)

theorem hwPow2RL_valid (N : Nat) :
    (∀ s, WeakMonoHW (hwPow2RL N s)) ∧
    (∀ s, StrictMonoHW (hwPow2RL N s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalRL (hwPow2RL N) r.2 p) (evalRL (hwPow2RL N) r.1 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> simp only [hwPow2RL, hwLe] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> simp only [hwPow2RL, hwLt] <;> omega
  · intro r hr ⟨x, y⟩
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalRL, hwPow2RL, hwLe] <;> omega

private theorem hwPow2RL_rep_f (N k x y : Nat) (hy : y ≤ N) :
    evalRL (hwPow2RL N) (List.replicate k f) (x, y) = (x, min (y + k) N) := by
  induction k with
  | zero =>
    simp only [List.replicate, evalRL, Nat.add_zero]
    exact Prod.ext rfl (Nat.min_eq_left hy).symm
  | succ k ih =>
    simp only [List.replicate, evalRL]
    rw [ih]
    simp only [hwPow2RL]
    exact Prod.ext rfl (by omega)

theorem hwPow2RL_eval_pow2 (N k : Nat) (p : Nat × Nat) :
    evalRL (hwPow2RL N) (L :: (List.replicate k f ++ [R])) p = (p.1 + min k N, 0) := by
  rcases p with ⟨x, y⟩
  simp only [evalRL]
  rw [evalRL_append]
  simp only [evalRL, hwPow2RL]
  rw [hwPow2RL_rep_f N k x 0 (Nat.zero_le N)]
  simp only [Nat.zero_add]
  exact Prod.ext (by omega) rfl

theorem hwPow2RL_strict_pow2_chain (N k : Nat) (hk : k < N) (p : Nat × Nat) :
    hwLt (evalRL (hwPow2RL N) (L :: (List.replicate k f ++ [R])) p)
         (evalRL (hwPow2RL N) (L :: (List.replicate (k + 1) f ++ [R])) p) := by
  rw [hwPow2RL_eval_pow2, hwPow2RL_eval_pow2]
  simp only [hwLt]
  omega

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 3: Multi-Branch Family `2^k`, `3·2^k`, `5·2^k` in 2D Nonlinear HW2 (LR)
-- ═══════════════════════════════════════════════════════════════════════════

def hwBranch35LR (N : Nat) : Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, _) => (x, 0)
  | f,  (x, y) => (x, min (y + 1) N)
  | t,  (x, y) => (x, if y ≤ 1 then 3 else N)
  | d0, (x, y) => (x, if y = 0 then 3 else N)
  | d1, (x, y) => (x, if y = 0 then 2 else N)
  | d2, (x, y) => (x, if y ≤ 1 then 3 else N)
  | R,  (x, y) => (x + min y N, 0)

theorem hwBranch35LR_valid (N : Nat) (hN : 4 ≤ N) :
    (∀ s, WeakMonoHW (hwBranch35LR N s)) ∧
    (∀ s, StrictMonoHW (hwBranch35LR N s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalLR (hwBranch35LR N) r.2 p) (evalLR (hwBranch35LR N) r.1 p)) := by
  have hN0 : ¬ (N = 0) := by omega
  have hN1 : ¬ (N ≤ 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> rcases y₁ with _ | _ | y₁ <;> rcases y₂ with _ | _ | y₂ <;>
      simp [hwBranch35LR, hwLe] at hx hy ⊢ <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> rcases y₁ with _ | _ | y₁ <;> rcases y₂ with _ | _ | y₂ <;>
      simp [hwBranch35LR, hwLt] at hx hy ⊢ <;> omega
  · intro r hr ⟨x, y⟩
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases y with _ | _ | _ | y <;> simp [evalLR, hwBranch35LR, hwLe, hN0, hN1] <;>
      (try split) <;> (try omega)
    change N ≤ if min (y + 1 + 1 + 1 + 1) N ≤ 1 then 3 else N
    split <;> omega

private theorem hwBranch35LR_rep_f (N k x y : Nat) (hy : y ≤ N) :
    evalLR (hwBranch35LR N) (List.replicate k f) (x, y) = (x, min (y + k) N) := by
  induction k generalizing y with
  | zero =>
    simp only [List.replicate, evalLR, Nat.add_zero]
    exact Prod.ext rfl (Nat.min_eq_left hy).symm
  | succ k ih =>
    simp only [List.replicate, evalLR, hwBranch35LR]
    have hle : min (y + 1) N ≤ N := Nat.min_le_right _ _
    rw [ih (min (y + 1) N) hle]
    exact Prod.ext rfl (by omega)

/-- Strict decrease along `3 · 2^(k+1) → 3 · 2^k` (e.g. `6 → 3`, `12 → 6`, `24 → 12`, ...) for `3 + k < N`. -/
theorem hwBranch35LR_strict_3_chain (N k : Nat) (hN : 4 ≤ N) (hk : 3 + k < N) (p : Nat × Nat) :
    hwLt (evalLR (hwBranch35LR N) (L :: t :: (List.replicate k f ++ [R])) p)
         (evalLR (hwBranch35LR N) (L :: t :: (List.replicate (k + 1) f ++ [R])) p) := by
  rcases p with ⟨x, y⟩
  simp only [evalLR, hwBranch35LR]
  have h01 : (0 : Nat) ≤ 1 := by omega
  simp only [h01, ↓reduceIte]
  rw [evalLR_append, evalLR_append,
      hwBranch35LR_rep_f N k x 3 (by omega),
      hwBranch35LR_rep_f N (k + 1) x 3 (by omega)]
  simp only [evalLR, hwBranch35LR, hwLt]
  omega

/-- Strict decrease along `5 · 2^(k+1) → 5 · 2^k` (e.g. `10 → 5`, `20 → 10`, `40 → 20`, ...) for `3 + k < N`. -/
theorem hwBranch35LR_strict_5_chain (N k : Nat) (hN : 4 ≤ N) (hk : 3 + k < N) (p : Nat × Nat) :
    hwLt (evalLR (hwBranch35LR N) (L :: f :: t :: (List.replicate k f ++ [R])) p)
         (evalLR (hwBranch35LR N) (L :: f :: t :: (List.replicate (k + 1) f ++ [R])) p) := by
  rcases p with ⟨x, y⟩
  have h1 : min 1 N = 1 := by omega
  have h11 : (1 : Nat) ≤ 1 := by omega
  simp only [evalLR, hwBranch35LR, Nat.zero_add, h1, h11, ↓reduceIte]
  rw [evalLR_append, evalLR_append,
      hwBranch35LR_rep_f N k x 3 (by omega),
      hwBranch35LR_rep_f N (k + 1) x 3 (by omega)]
  simp only [evalLR, hwBranch35LR, hwLt]
  omega

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 3B: Strict Odd Collatz Step `3 → 5` (`L t R >_hw L 2 R`) in 2D HW2 (RL)
-- ═══════════════════════════════════════════════════════════════════════════

/-- 4-state global nonlinear `x + h(y)` HW2 witness in RL that strictly decreases
    the odd Collatz step `3 → 5` (`L t R >_hw L 2 R` and `L t R >_hw L f t R`)
    at EVERY valuation `(x, y) : Nat × Nat`. -/
def hwOdd3to5RL : Sym → (Nat × Nat) → (Nat × Nat)
  | f,  (x, y) => (x, if y ≤ 2 then 1 else 3)
  | t,  (x, y) => (x + (if y ≤ 2 then 0 else 2), if y = 0 then 0 else if y ≤ 2 then 1 else 2)
  | d0, (x, y) => (x + (if y ≤ 2 then 0 else 1), if y ≤ 1 then 0 else if y = 2 then 1 else 3)
  | d1, (x, y) => (x + (if y ≤ 2 then 0 else 2), if y ≤ 2 then 0 else 1)
  | d2, (x, y) => (x + (if y ≤ 2 then 0 else 2), if y ≤ 2 then 0 else 1)
  | L,  (x, y) => (x + (if y ≤ 1 then 0 else if y = 2 then 1 else 2), 0)
  | R,  (x, _) => (x, 3)

theorem hwOdd3to5RL_valid :
    (∀ s, WeakMonoHW (hwOdd3to5RL s)) ∧
    (∀ s, StrictMonoHW (hwOdd3to5RL s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalRL hwOdd3to5RL r.2 p) (evalRL hwOdd3to5RL r.1 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> rcases y₁ with _ | _ | _ | y₁ <;> rcases y₂ with _ | _ | _ | y₂ <;>
      simp [hwOdd3to5RL, hwLe] at hx hy ⊢ <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> rcases y₁ with _ | _ | _ | y₁ <;> rcases y₂ with _ | _ | _ | y₂ <;>
      simp [hwOdd3to5RL, hwLt] at hx hy ⊢ <;> omega
  · intro r hr ⟨x, y⟩
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases y with _ | _ | _ | y <;> simp [evalRL, hwOdd3to5RL, hwLe] <;> omega

/-- Strict decrease on the odd Collatz step `3 → 5` (`L t R → L 2 R`) at ALL `(x, y)`. -/
theorem hwOdd3to5RL_strict_3_to_5 (p : Nat × Nat) :
    hwLt (evalRL hwOdd3to5RL [L, d2, R] p) (evalRL hwOdd3to5RL [L, t, R] p) ∧
    hwLt (evalRL hwOdd3to5RL [L, f, t, R] p) (evalRL hwOdd3to5RL [L, t, R] p) := by
  rcases p with ⟨x, y⟩
  simp [evalRL, hwOdd3to5RL, hwLt]

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 3C: Complete Collatz Orbit `3 → 5 → 8 → 4 → 2 → 1` + Arbitrary `2^N`
--          Chain Simultaneously in Pure 2D Nonlinear `x + h(y)` HW2 (RL)
-- ═══════════════════════════════════════════════════════════════════════════

/--
  For ANY `N ≥ 3`, this pure 2D nonlinear `x + h(y)` HW2 family in RL:
  - satisfies `WeakMonoHW`, `StrictMonoHW`, and globally weakly orients all 11 rules of `collatz-T`;
  - evaluates `L f^k R` (`2^k`) to `(x + 2 + min k N, 0)` for ALL `k`;
  - evaluates `L 2 R` and `L f t R` (`5`) to `(x + N + 3, 0)`;
  - evaluates `L t R` (`3`) to `(x + N + 4, 0)`.
  Thus every step of the full Collatz orbit `3 → 5 → 8 → 4 → 2 → 1` AND every
  power-of-two step `2^N → 2^(N-1) → ... → 8 → 4 → 2 → 1` strictly decreases
  simultaneously in a single 2D `Nat × Nat` interpretation!
-/
def hwOrbit3AndPow2RL (N : Nat) : Sym → (Nat × Nat) → (Nat × Nat)
  | f,  (x, y) => (x, if y ≤ 2 then 0 else min (y + 1) (N + 3))
  | t,  (x, y) => (x + (if y ≤ 2 then 0 else N + 3), if y ≤ 2 then 0 else if y ≤ 4 then 1 else 2)
  | d0, (x, y) => (x + (if y ≤ 2 then 0 else N + 5), 0)
  | d1, (x, y) => (x + (if y ≤ 2 then y else N + 3), 0)
  | d2, (x, y) => (x + (if y ≤ 2 then 0 else N + 3), 0)
  | L,  (x, y) => (x + (if y ≤ 2 then y else min (y - 1) (N + 2)), 0)
  | R,  (x, _) => (x, 3)

theorem hwOrbit3AndPow2RL_valid (N : Nat) (hN : 3 ≤ N) :
    (∀ s, WeakMonoHW (hwOrbit3AndPow2RL N s)) ∧
    (∀ s, StrictMonoHW (hwOrbit3AndPow2RL N s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalRL (hwOrbit3AndPow2RL N) r.2 p) (evalRL (hwOrbit3AndPow2RL N) r.1 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> rcases y₁ with _ | _ | _ | _ | _ | y₁ <;> rcases y₂ with _ | _ | _ | _ | _ | y₂ <;>
      simp [hwOrbit3AndPow2RL, hwLe] at hx hy ⊢ <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    cases s <;> rcases y₁ with _ | _ | _ | _ | _ | y₁ <;> rcases y₂ with _ | _ | _ | _ | _ | y₂ <;>
      simp [hwOrbit3AndPow2RL, hwLt] at hx hy ⊢ <;> omega
  · intro r hr ⟨x, y⟩
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases y with _ | _ | _ | _ | _ | y <;> simp [evalRL, hwOrbit3AndPow2RL, hwLe] <;>
      (repeat (first | split | omega))

private theorem hwOrbit3AndPow2RL_rep_f (N k x y : Nat) (hlo : 3 ≤ y) (hhi : y ≤ N + 3) :
    evalRL (hwOrbit3AndPow2RL N) (List.replicate k f) (x, y) = (x, min (y + k) (N + 3)) := by
  induction k with
  | zero =>
    simp only [List.replicate, evalRL, Nat.add_zero]
    exact Prod.ext rfl (Nat.min_eq_left hhi).symm
  | succ k ih =>
    simp only [List.replicate, evalRL]
    rw [ih]
    have hge3 : ¬ (min (y + k) (N + 3) ≤ 2) := by omega
    simp only [hwOrbit3AndPow2RL, hge3, ↓reduceIte]
    exact Prod.ext rfl (by omega)

theorem hwOrbit3AndPow2RL_eval_pow2 (N k : Nat) (hN : 3 ≤ N) (p : Nat × Nat) :
    evalRL (hwOrbit3AndPow2RL N) (L :: (List.replicate k f ++ [R])) p = (p.1 + 2 + min k N, 0) := by
  rcases p with ⟨x, y⟩
  simp only [evalRL]
  rw [evalRL_append]
  change hwOrbit3AndPow2RL N L (evalRL (hwOrbit3AndPow2RL N) (List.replicate k f) (x, 3)) = _
  rw [hwOrbit3AndPow2RL_rep_f N k x 3 (by omega) (by omega)]
  have hge3 : ¬ (min (3 + k) (N + 3) ≤ 2) := by omega
  simp only [hwOrbit3AndPow2RL, hge3, ↓reduceIte]
  exact Prod.ext (by omega) rfl

/-- Complete 5-step Collatz orbit `3 → 5 → 8 → 4 → 2 → 1` strictly decreasing at ALL `(x, y)`! -/
theorem hwOrbit3AndPow2RL_complete_orbit_3 (N : Nat) (hN : 3 ≤ N) (p : Nat × Nat) :
    hwLt (evalRL (hwOrbit3AndPow2RL N) [L, d2, R] p) (evalRL (hwOrbit3AndPow2RL N) [L, t, R] p) ∧
    hwLt (evalRL (hwOrbit3AndPow2RL N) [L, f, t, R] p) (evalRL (hwOrbit3AndPow2RL N) [L, t, R] p) ∧
    hwLt (evalRL (hwOrbit3AndPow2RL N) [L, f, f, f, R] p) (evalRL (hwOrbit3AndPow2RL N) [L, f, t, R] p) ∧
    hwLt (evalRL (hwOrbit3AndPow2RL N) [L, f, f, R] p) (evalRL (hwOrbit3AndPow2RL N) [L, f, f, f, R] p) ∧
    hwLt (evalRL (hwOrbit3AndPow2RL N) [L, f, R] p) (evalRL (hwOrbit3AndPow2RL N) [L, f, f, R] p) ∧
    hwLt (evalRL (hwOrbit3AndPow2RL N) [L, R] p) (evalRL (hwOrbit3AndPow2RL N) [L, f, R] p) := by
  have h8 := hwOrbit3AndPow2RL_eval_pow2 N 3 hN p
  have h4 := hwOrbit3AndPow2RL_eval_pow2 N 2 hN p
  have h2 := hwOrbit3AndPow2RL_eval_pow2 N 1 hN p
  have h1 := hwOrbit3AndPow2RL_eval_pow2 N 0 hN p
  simp only [List.replicate, List.cons_append, List.nil_append] at h8 h4 h2 h1
  rcases p with ⟨x, y⟩
  simp only at h8 h4 h2 h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalRL, hwOrbit3AndPow2RL, hwLt]
  · simp [evalRL, hwOrbit3AndPow2RL, hwLt]
  · rw [h8]; simp [evalRL, hwOrbit3AndPow2RL, hwLt]; omega
  · rw [h4, h8]; simp [hwLt]; omega
  · rw [h2, h4]; simp [hwLt]; omega
  · rw [h1, h2]; simp [hwLt]; omega

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 4: Formal Soundness — Uniform Strictness of ANY Single Rule ⇒ SN({r₀}/R)
-- ═══════════════════════════════════════════════════════════════════════════

def RewritesWith (r : List Sym × List Sym) (s t : List Sym) : Prop :=
  ∃ u v : List Sym, s = u ++ r.1 ++ v ∧ t = u ++ r.2 ++ v

def StepR (rules : List (List Sym × List Sym)) (s t : List Sym) : Prop :=
  ∃ r ∈ rules, RewritesWith r s t

private theorem evalLR_weakMono (I : Sym → (Nat × Nat) → (Nat × Nat))
    (hw : ∀ s, WeakMonoHW (I s)) (w : List Sym) {p q : Nat × Nat} (h : hwLe p q) :
    hwLe (evalLR I w p) (evalLR I w q) := by
  induction w generalizing p q with
  | nil => exact h
  | cons s ws ih => exact ih (hw s p q h)

private theorem evalLR_strictMono (I : Sym → (Nat × Nat) → (Nat × Nat))
    (hs : ∀ s, StrictMonoHW (I s)) (w : List Sym) {p q : Nat × Nat} (h : hwLt p q) :
    hwLt (evalLR I w p) (evalLR I w q) := by
  induction w generalizing p q with
  | nil => exact h
  | cons s ws ih => exact ih (hs s p q h)

private theorem evalRL_weakMono (I : Sym → (Nat × Nat) → (Nat × Nat))
    (hw : ∀ s, WeakMonoHW (I s)) (w : List Sym) {p q : Nat × Nat} (h : hwLe p q) :
    hwLe (evalRL I w p) (evalRL I w q) := by
  induction w with
  | nil => exact h
  | cons s ws ih => exact hw s _ _ ih

private theorem evalRL_strictMono (I : Sym → (Nat × Nat) → (Nat × Nat))
    (hs : ∀ s, StrictMonoHW (I s)) (w : List Sym) {p q : Nat × Nat} (h : hwLt p q) :
    hwLt (evalRL I w p) (evalRL I w q) := by
  induction w with
  | nil => exact h
  | cons s ws ih => exact hs s _ _ ih

private theorem no_infinite_nat_drops (f : Nat → Nat)
    (hdec : ∀ n, f (n + 1) ≤ f n)
    (hinf : ∀ n, ∃ m, n ≤ m ∧ f (m + 1) < f m) : False := by
  have hmono : ∀ a b, a ≤ b → f b ≤ f a := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]
      exact Nat.le_refl _
    | succ b ih =>
      by_cases hle : a ≤ b
      · exact Nat.le_trans (hdec b) (ih hle)
      · have ha : a = b + 1 := by omega
        rw [ha]
        exact Nat.le_refl _
  have haux : ∀ k, ∀ n, f n = k → False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n hn
      obtain ⟨m, hnm, hlt⟩ := hinf n
      have hfm : f m ≤ f n := hmono n m hnm
      have hdrop : f (m + 1) < k := by omega
      exact ih (f (m + 1)) hdrop (m + 1) rfl
  exact haux (f 0) 0 rfl

/--
  Any globally admissible `HW2` interpretation (LR) weakly orienting `collatzRules`
  and uniformly strictly orienting ANY single rule `r₀` proves relative termination
  `SN({r₀} / collatzRules)`: no infinite rewrite sequence can use `r₀` infinitely often.
  Combined with YAH (2023) §4.3 Table 1 (`SN(collatzRules \ {r₀})` for all 11 rules),
  uniform strictness of ANY bare rule under `WeakMonoHW + StrictMonoHW` implies Collatz.
-/
theorem hw2_relative_termination_LR
    (I : Sym → (Nat × Nat) → (Nat × Nat))
    (hmw : ∀ s, WeakMonoHW (I s))
    (hms : ∀ s, StrictMonoHW (I s))
    (hweak : ∀ r ∈ collatzRules, ∀ p, hwLe (evalLR I r.2 p) (evalLR I r.1 p))
    (r₀ : List Sym × List Sym)
    (hstrict : ∀ p, hwLt (evalLR I r₀.2 p) (evalLR I r₀.1 p))
    (seq : Nat → List Sym)
    (hsteps : ∀ n, StepR collatzRules (seq n) (seq (n + 1)))
    (hinf : ∀ n, ∃ m, n ≤ m ∧ RewritesWith r₀ (seq m) (seq (m + 1))) : False := by
  apply no_infinite_nat_drops (fun n => (evalLR I (seq n) (0, 0)).1)
  · intro n
    obtain ⟨r, hr, u, v, h1, h2⟩ := hsteps n
    rw [h1, h2, evalLR_append, evalLR_append, evalLR_append, evalLR_append]
    exact (evalLR_weakMono I hmw v (hweak r hr (evalLR I u (0, 0)))).1
  · intro n
    obtain ⟨m, hnm, u, v, h1, h2⟩ := hinf n
    refine ⟨m, hnm, ?_⟩
    rw [h1, h2, evalLR_append, evalLR_append, evalLR_append, evalLR_append]
    exact (evalLR_strictMono I hms v (hstrict (evalLR I u (0, 0)))).1

theorem hw2_relative_termination_RL
    (I : Sym → (Nat × Nat) → (Nat × Nat))
    (hmw : ∀ s, WeakMonoHW (I s))
    (hms : ∀ s, StrictMonoHW (I s))
    (hweak : ∀ r ∈ collatzRules, ∀ p, hwLe (evalRL I r.2 p) (evalRL I r.1 p))
    (r₀ : List Sym × List Sym)
    (hstrict : ∀ p, hwLt (evalRL I r₀.2 p) (evalRL I r₀.1 p))
    (seq : Nat → List Sym)
    (hsteps : ∀ n, StepR collatzRules (seq n) (seq (n + 1)))
    (hinf : ∀ n, ∃ m, n ≤ m ∧ RewritesWith r₀ (seq m) (seq (m + 1))) : False := by
  apply no_infinite_nat_drops (fun n => (evalRL I (seq n) (0, 0)).1)
  · intro n
    obtain ⟨r, hr, u, v, h1, h2⟩ := hsteps n
    rw [h1, h2, evalRL_append, evalRL_append, evalRL_append, evalRL_append]
    exact (evalRL_weakMono I hmw u (hweak r hr (evalRL I v (0, 0)))).1
  · intro n
    obtain ⟨m, hnm, u, v, h1, h2⟩ := hinf n
    refine ⟨m, hnm, ?_⟩
    rw [h1, h2, evalRL_append, evalRL_append, evalRL_append, evalRL_append]
    exact (evalRL_strictMono I hms u (hstrict (evalRL I v (0, 0)))).1

#print axioms hwPow2LR_valid
#print axioms hwPow2LR_strict_pow2_chain
#print axioms hwPow2LR_strict_5_to_8
#print axioms hwPow2LR_strict_21_to_32
#print axioms hwPow2RL_valid
#print axioms hwPow2RL_strict_pow2_chain
#print axioms hwBranch35LR_valid
#print axioms hwBranch35LR_strict_3_chain
#print axioms hwBranch35LR_strict_5_chain
#print axioms hwOdd3to5RL_valid
#print axioms hwOdd3to5RL_strict_3_to_5
#print axioms hwOrbit3AndPow2RL_valid
#print axioms hwOrbit3AndPow2RL_eval_pow2
#print axioms hwOrbit3AndPow2RL_complete_orbit_3
#print axioms hw2_relative_termination_LR
#print axioms hw2_relative_termination_RL

end NeonHW2

end NeonOrbit

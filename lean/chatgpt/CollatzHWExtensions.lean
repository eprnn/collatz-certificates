/-
  Collatz rewriting: complete readout classifications, an additive triangular
  rigidity theorem, and a globally compatible shifted three-level witness.
  Standalone Lean 4.36.0; no explicit imports, Mathlib, additional axioms, or sorry.
  The original checked HW construction is retained in the first section.
  See CollatzHWResearchNotes.md and CollatzHWExtensionsVerification.txt.
-/

/-
  Pure Lean 4 (zero imports, zero `sorry`).
  Separates total well-orders from the Hofbauer–Waldmann partial order on `Nat × Nat`:
  1) `hw2_escapes_lwr_collapse`:
     Constructs a weakly & strictly Hofbauer–Waldmann monotone interpretation on
     `Nat × Nat` (6 affine maps + one 1-bit step function on `R`) that weakly
     orients ALL 11 rules of `collatz-T` globally AND strictly distinguishes valid
     Collatz words (`L f R ≺ L f f R`, corresponding to the Collatz step 4 → 2).
  2) `phiR_rigidity`:
     Proves the exact ceiling of this embedding: any weakly increasing `φ : Nat → Nat`
     satisfying `φ (3 * y + 2) ≤ φ (2 * y + 1)` for all `y` must satisfy `φ 2 = φ 1`
     and `φ n = φ 3` for every `n ≥ 3`.
-/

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

/-- Left-to-right composition: [a b](p) = b(a(p)). -/
def evalLR {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      p => p
  | s :: ss, p => evalLR I ss (I s p)

-- ── Hofbauer–Waldmann partial order on Nat × Nat ────────────────────────────

def hwLe (p q : Nat × Nat) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2

def hwLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∧ p.2 ≤ q.2

def WeakMonoHW (g : Nat × Nat → Nat × Nat) : Prop :=
  ∀ p q, hwLe p q → hwLe (g p) (g q)

def StrictMonoHW (g : Nat × Nat → Nat × Nat) : Prop :=
  ∀ p q, hwLt p q → hwLt (g p) (g q)

-- ── 1-bit nonlinear witness on Nat × Nat ────────────────────────────────────

def phiR (y : Nat) : Nat :=
  if 3 ≤ y then 1 else 0

private theorem phiR_mono {a b : Nat} (h : a ≤ b) : phiR a ≤ phiR b := by
  unfold phiR
  split <;> split <;> omega

private theorem phiR_tR (y : Nat) : phiR (3 * y + 2) ≤ phiR (2 * y + 1) := by
  unfold phiR
  split <;> split <;> omega

def hwI : Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, _) => (x, 1)
  | f,  (x, y) => (x, 2 * y)
  | t,  (x, y) => (x, 2 * y + 1)
  | d0, (x, y) => (x, 3 * y)
  | d1, (x, y) => (x, 3 * y + 1)
  | d2, (x, y) => (x, 3 * y + 2)
  | R,  (x, y) => (x + phiR y, 0)

/--
  Over the Hofbauer–Waldmann partial order on `Nat × Nat`, `L w R` collapse fails:
  all 11 rules are weakly oriented globally, every symbol is weakly and strictly
  HW-monotone, and `L f f R` strictly dominates `L f R` at every input `(x, y)`.
-/
theorem hw2_escapes_lwr_collapse :
    (∀ s, WeakMonoHW (hwI s)) ∧
    (∀ s, StrictMonoHW (hwI s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalLR hwI r.2 p) (evalLR hwI r.1 p)) ∧
    (∀ p, hwLt (evalLR hwI [L, f, R] p) (evalLR hwI [L, f, f, R] p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : phiR y₁ ≤ phiR y₂ := phiR_mono hy
    cases s <;> simp only [hwI, hwLe] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : phiR y₁ ≤ phiR y₂ := phiR_mono hy
    cases s <;> simp only [hwI, hwLt] <;> omega
  · intro r hr ⟨x, y⟩
    have hfR : phiR y ≤ phiR (2 * y) := phiR_mono (by omega)
    have htR : phiR (3 * y + 2) ≤ phiR (2 * y + 1) := phiR_tR y
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwI, hwLe] <;> omega
  · intro ⟨x, y⟩
    simp [evalLR, hwI, hwLt, phiR]

-- ── Exact plateau ceiling of the base-2/base-3 embedding ────────────────────

private theorem phiR_plateau_aux (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    ∀ k m, 3 ≤ m → m ≤ k + 3 → φ m = φ 3 := by
  intro k
  induction k with
  | zero =>
    intro m hlo hhi
    have hm : m = 3 := by omega
    rw [hm]
  | succ k ih =>
    intro m hlo hhi
    by_cases hle : m ≤ k + 3
    · exact ih m hlo hle
    · have hm : m = k + 4 := by omega
      rw [hm]
      have hy_lo : 3 ≤ 2 * ((k + 2) / 2) + 1 := by omega
      have hy_hi : 2 * ((k + 2) / 2) + 1 ≤ k + 3 := by omega
      have hy_cov : k + 4 ≤ 3 * ((k + 2) / 2) + 2 := by omega
      have h1 : φ 3 ≤ φ (k + 4) := hmono 3 (k + 4) (by omega)
      have h2 : φ (k + 4) ≤ φ (3 * ((k + 2) / 2) + 2) := hmono (k + 4) _ hy_cov
      have h3 : φ (3 * ((k + 2) / 2) + 2) ≤ φ (2 * ((k + 2) / 2) + 1) := htR ((k + 2) / 2)
      have h4 : φ (2 * ((k + 2) / 2) + 1) = φ 3 := ih _ hy_lo hy_hi
      omega

/--
  Any weakly increasing readout `φ : Nat → Nat` compatible with `t R → 2 R`
  under the exact Collatz embedding is pinned to `φ 2 = φ 1` and a constant
  plateau `φ n = φ 3` for all `n ≥ 3`.
-/
theorem phiR_rigidity (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    φ 2 = φ 1 ∧ ∀ n, 3 ≤ n → φ n = φ 3 := by
  constructor
  · have h1 : φ 1 ≤ φ 2 := hmono 1 2 (by omega)
    have h2 := htR 0
    simp only [Nat.mul_zero, Nat.zero_add] at h2
    omega
  · intro n hn
    exact phiR_plateau_aux φ hmono htR (n - 3) n hn (by omega)

-- ── Complete characterization, with a matching converse ───────────────────

def ReadoutMonotone (φ : Nat → Nat) : Prop :=
  ∀ a b, a ≤ b → φ a ≤ φ b

/-- Three ordered values: one at zero, one at 1 and 2, and one above 2. -/
def ThreeLevelReadout (a b c n : Nat) : Nat :=
  if n = 0 then a else if n ≤ 2 then b else c

private theorem threeLevelReadout_mono (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ReadoutMonotone (ThreeLevelReadout a b c) := by
  intro u v huv
  by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;>
    by_cases hu2 : u ≤ 2 <;> by_cases hv2 : v ≤ 2 <;>
    simp only [ThreeLevelReadout, hu0, hv0, hu2, hv2, ite_true, ite_false] <;> omega

private theorem threeLevelReadout_tR (a b c y : Nat) :
    ThreeLevelReadout a b c (3 * y + 2) ≤
      ThreeLevelReadout a b c (2 * y + 1) := by
  by_cases hy : y = 0
  · subst y
    simp [ThreeLevelReadout]
  · have h30 : 3 * y + 2 ≠ 0 := by omega
    have h20 : 2 * y + 1 ≠ 0 := by omega
    have h32 : ¬ 3 * y + 2 ≤ 2 := by omega
    have h22 : ¬ 2 * y + 1 ≤ 2 := by omega
    simp [ThreeLevelReadout, h32, h22]

/-- Exact iff characterization of all globally compatible monotone readouts. -/
theorem phiR_global_iff (φ : Nat → Nat) :
    (ReadoutMonotone φ ∧ ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) ↔
      ∃ a b c : Nat, a ≤ b ∧ b ≤ c ∧
        ∀ n, φ n = ThreeLevelReadout a b c n := by
  constructor
  · rintro ⟨hmono, htR⟩
    have hrig := phiR_rigidity φ hmono htR
    refine ⟨φ 0, φ 1, φ 3, hmono 0 1 (by omega), hmono 1 3 (by omega), ?_⟩
    intro n
    by_cases hn0 : n = 0
    · subst n
      simp [ThreeLevelReadout]
    · by_cases hn2 : n ≤ 2
      · have hn12 : n = 1 ∨ n = 2 := by omega
        rcases hn12 with rfl | rfl
        · simp [ThreeLevelReadout]
        · simpa [ThreeLevelReadout] using hrig.1
      · have hntail := hrig.2 n (by omega)
        simpa [ThreeLevelReadout, hn0, hn2] using hntail
  · rintro ⟨a, b, c, hab, hbc, hval⟩
    constructor
    · intro u v huv
      rw [hval u, hval v]
      exact threeLevelReadout_mono a b c hab hbc u v huv
    · intro y
      rw [hval (3 * y + 2), hval (2 * y + 1)]
      exact threeLevelReadout_tR a b c y

-- ── Positive-input compatibility: the 1-versus-2 gap is available ─────────

private theorem phiR_positive_plateau_aux (φ : Nat → Nat)
    (hmono : ReadoutMonotone φ)
    (htR : ∀ y, 1 ≤ y → φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    ∀ k m, 3 ≤ m → m ≤ k + 3 → φ m = φ 3 := by
  intro k
  induction k with
  | zero =>
    intro m hlo hhi
    have hm : m = 3 := by omega
    rw [hm]
  | succ k ih =>
    intro m hlo hhi
    by_cases hle : m ≤ k + 3
    · exact ih m hlo hle
    · have hm : m = k + 4 := by omega
      rw [hm]
      have hy_pos : 1 ≤ (k + 2) / 2 := by omega
      have hy_lo : 3 ≤ 2 * ((k + 2) / 2) + 1 := by omega
      have hy_hi : 2 * ((k + 2) / 2) + 1 ≤ k + 3 := by omega
      have hy_cov : k + 4 ≤ 3 * ((k + 2) / 2) + 2 := by omega
      have h1 : φ 3 ≤ φ (k + 4) := hmono 3 (k + 4) (by omega)
      have h2 : φ (k + 4) ≤ φ (3 * ((k + 2) / 2) + 2) :=
        hmono (k + 4) _ hy_cov
      have h3 : φ (3 * ((k + 2) / 2) + 2) ≤ φ (2 * ((k + 2) / 2) + 1) :=
        htR ((k + 2) / 2) hy_pos
      have h4 : φ (2 * ((k + 2) / 2) + 1) = φ 3 := ih _ hy_lo hy_hi
      omega

/-- The positive-input condition forces exactly the tail plateau, beyond monotonicity. -/
theorem phiR_positive_iff (φ : Nat → Nat) :
    (ReadoutMonotone φ ∧
      ∀ y, 1 ≤ y → φ (3 * y + 2) ≤ φ (2 * y + 1)) ↔
    (ReadoutMonotone φ ∧ ∀ n, 3 ≤ n → φ n = φ 3) := by
  constructor
  · rintro ⟨hmono, htR⟩
    refine ⟨hmono, ?_⟩
    intro n hn
    exact phiR_positive_plateau_aux φ hmono htR (n - 3) n hn (by omega)
  · rintro ⟨hmono, htail⟩
    refine ⟨hmono, ?_⟩
    intro y hy
    rw [htail (3 * y + 2) (by omega), htail (2 * y + 1) (by omega)]
    exact Nat.le_refl _

/-- Monotone readouts distinguish 1 from 2 precisely when global y=0 compatibility is dropped. -/
theorem positive_readout_separates_one_two :
    ∃ φ : Nat → Nat,
      ReadoutMonotone φ ∧
      (∀ y, 1 ≤ y → φ (3 * y + 2) ≤ φ (2 * y + 1)) ∧
      φ 1 < φ 2 ∧
      ¬ (∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) := by
  let φ : Nat → Nat := fun n => if n ≤ 1 then 0 else if n = 2 then 1 else 2
  have hmono : ReadoutMonotone φ := by
    intro a b hab
    by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1 <;>
      by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2 <;>
      simp [φ, ha1, hb1, ha2, hb2] <;> omega
  have htail : ∀ n, 3 ≤ n → φ n = φ 3 := by
    intro n hn
    have hn1 : ¬ n ≤ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    simp [φ, hn1, hn2]
  have hpositive := (phiR_positive_iff φ).2 ⟨hmono, htail⟩
  refine ⟨φ, hmono, hpositive.2, ?_, ?_⟩
  · decide
  · intro hglobal
    have hzero := hglobal 0
    simp [φ] at hzero



-- Generalized readout family, with its exact strictness ceiling.

def hwIWithReadout (φ : Nat → Nat) : Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, _) => (x, 1)
  | f,  (x, y) => (x, 2 * y)
  | t,  (x, y) => (x, 2 * y + 1)
  | d0, (x, y) => (x, 3 * y)
  | d1, (x, y) => (x, 3 * y + 1)
  | d2, (x, y) => (x, 3 * y + 2)
  | R,  (x, y) => (x + φ y, 0)

theorem hw_readout_family_compatible (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    (∀ s, WeakMonoHW (hwIWithReadout φ s)) ∧
    (∀ s, StrictMonoHW (hwIWithReadout φ s)) ∧
    (∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwIWithReadout φ) r.2 p)
           (evalLR (hwIWithReadout φ) r.1 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : φ y₁ ≤ φ y₂ := hmono y₁ y₂ hy
    cases s <;> simp only [hwIWithReadout, hwLe] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : φ y₁ ≤ φ y₂ := hmono y₁ y₂ hy
    cases s <;> simp only [hwIWithReadout, hwLt] <;> omega
  · intro r hr ⟨x, y⟩
    have hfR : φ y ≤ φ (2 * y) := hmono y (2 * y) (by omega)
    have htR' : φ (3 * y + 2) ≤ φ (2 * y + 1) := htR y
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwIWithReadout, hwLe] <;> omega

/-- The two scalar readout conditions are exactly the compatibility requirements. -/
theorem hw_readout_family_compatible_iff (φ : Nat → Nat) :
    ((∀ s, WeakMonoHW (hwIWithReadout φ s)) ∧
     (∀ s, StrictMonoHW (hwIWithReadout φ s)) ∧
     (∀ r ∈ collatzRules, ∀ p,
       hwLe (evalLR (hwIWithReadout φ) r.2 p)
            (evalLR (hwIWithReadout φ) r.1 p))) ↔
    (∀ a b, a ≤ b → φ a ≤ φ b) ∧
    (∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) := by
  constructor
  · intro ⟨hweak, _, hrules⟩
    constructor
    · intro a b hab
      have h := hweak R (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
      simpa [hwIWithReadout, hwLe] using h
    · intro y
      have h := hrules ([t, R], [d2, R]) (by decide) (0, y)
      simpa [evalLR, hwIWithReadout, hwLe] using h
  · intro ⟨hmono, htR⟩
    exact hw_readout_family_compatible φ hmono htR

theorem hw_readout_tR_equality (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) (p : Nat × Nat) :
    evalLR (hwIWithReadout φ) [d2, R] p =
    evalLR (hwIWithReadout φ) [t, R] p := by
  rcases p with ⟨x, y⟩
  have hlo := hmono (2 * y + 1) (3 * y + 2) (by omega)
  have heq : φ (3 * y + 2) = φ (2 * y + 1) := by have hhi := htR y; omega
  simp only [evalLR, hwIWithReadout, heq]

theorem hw_readout_other_rules_equal (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1))
    (r : List Sym × List Sym) (hr : r ∈ collatzRules)
    (hne : r ≠ ([f, R], [R])) (p : Nat × Nat) :
    evalLR (hwIWithReadout φ) r.2 p =
    evalLR (hwIWithReadout φ) r.1 p := by
  rcases p with ⟨x, y⟩
  have hnum : φ (3 * y + 2) = φ (2 * y + 1) := by
    have hlo := hmono (2 * y + 1) (3 * y + 2) (by omega)
    have hhi := htR y
    omega
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    simp only [evalLR, hwIWithReadout, hnum] <;> (congr 1 <;> omega)

theorem hw_readout_fR_strict_iff (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) (x y : Nat) :
    hwLt (evalLR (hwIWithReadout φ) [R] (x, y))
         (evalLR (hwIWithReadout φ) [f, R] (x, y)) ↔
    y = 2 ∧ φ 1 < φ 3 := by
  rcases phiR_rigidity φ hmono htR with ⟨h12, htail⟩
  simp only [evalLR, hwIWithReadout, hwLt]
  by_cases hy0 : y = 0
  · subst y
    simp
  · by_cases hy1 : y = 1
    · subst y
      simp only [Nat.mul_one, h12]
      omega
    · by_cases hy2 : y = 2
      · subst y
        have h4 : φ 4 = φ 3 := htail 4 (by omega)
        simp [h12, h4]
      · have hy3 : 3 ≤ y := by omega
        have h2y : 3 ≤ 2 * y := by omega
        rw [htail y hy3, htail (2 * y) h2y]
        omega

theorem hw_readout_rule_strict_iff (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1))
    (r : List Sym × List Sym) (hr : r ∈ collatzRules) (x y : Nat) :
    hwLt (evalLR (hwIWithReadout φ) r.2 (x, y))
         (evalLR (hwIWithReadout φ) r.1 (x, y)) ↔
    r = ([f, R], [R]) ∧ y = 2 ∧ φ 1 < φ 3 := by
  by_cases heq : r = ([f, R], [R])
  · subst r
    simpa using hw_readout_fR_strict_iff φ hmono htR x y
  · have hsame := hw_readout_other_rules_equal φ hmono htR r hr heq (x, y)
    rw [hsame]
    simp only [hwLt]
    simp [heq]

/-- No rule of the original eleven-rule system is strict at every argument. -/
theorem hw_readout_no_uniform_strict_rule (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    ∀ r ∈ collatzRules, ¬ (∀ p,
      hwLt (evalLR (hwIWithReadout φ) r.2 p)
           (evalLR (hwIWithReadout φ) r.1 p)) := by
  intro r hr hstrict
  have h := (hw_readout_rule_strict_iff φ hmono htR r hr 0 0).mp (hstrict (0, 0))
  omega

def IsDigitHW : Sym → Prop
  | L => False
  | R => False
  | _ => True

def hwDigitAction : Sym → Nat → Nat
  | f, y => 2 * y
  | t, y => 2 * y + 1
  | d0, y => 3 * y
  | d1, y => 3 * y + 1
  | d2, y => 3 * y + 2
  | L, _ => 1
  | R, y => y

def hwNumber : List Sym → Nat → Nat
  | [], y => y
  | s :: ss, y => hwNumber ss (hwDigitAction s y)

def hwWordNumber (w : List Sym) : Nat := hwNumber w 1

private theorem hw_readout_digit (φ : Nat → Nat) (s : Sym)
    (hs : IsDigitHW s) (x y : Nat) :
    hwIWithReadout φ s (x, y) = (x, hwDigitAction s y) := by
  cases s <;> simp_all [IsDigitHW, hwIWithReadout, hwDigitAction]

private theorem hw_digit_positive (s : Sym) (hs : IsDigitHW s)
    (y : Nat) (hy : 1 ≤ y) : 1 ≤ hwDigitAction s y := by
  cases s <;> simp_all [IsDigitHW, hwDigitAction] <;> omega

theorem hw_readout_eval_digits (φ : Nat → Nat) (w : List Sym)
    (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwIWithReadout φ) w (x, y) = (x, hwNumber w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons s ws ih =>
    have hs : IsDigitHW s := hw s (by simp)
    have hws : ∀ z ∈ ws, IsDigitHW z := fun z hz => hw z (by simp [hz])
    simp only [evalLR, hwNumber]
    rw [hw_readout_digit φ s hs]
    exact ih hws (hwDigitAction s y)

theorem hw_number_positive (w : List Sym) (hw : ∀ s ∈ w, IsDigitHW s)
    (y : Nat) (hy : 1 ≤ y) : 1 ≤ hwNumber w y := by
  induction w generalizing y with
  | nil => exact hy
  | cons s ws ih =>
    have hs : IsDigitHW s := hw s (by simp)
    have hws : ∀ z ∈ ws, IsDigitHW z := fun z hz => hw z (by simp [hz])
    exact ih hws (hwDigitAction s y) (hw_digit_positive s hs y hy)

private theorem hw_evalLR_append {α : Type} (I : Sym → α → α)
    (u v : List Sym) (p : α) :
    evalLR I (u ++ v) p = evalLR I v (evalLR I u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons s us ih => exact ih (I s p)

/-- A canonical word computes its exact positive arithmetic value before R reads it. -/
theorem hw_readout_canonical_eval (φ : Nat → Nat) (w : List Sym)
    (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwIWithReadout φ) (L :: (w ++ [R])) (x, y) =
      (x + φ (hwWordNumber w), 0) := by
  simp only [evalLR, hwIWithReadout]
  rw [hw_evalLR_append, hw_readout_eval_digits φ w hw]
  rfl

/-- Every compatible terminal readout sees only the positive states 1/2 versus ≥3. -/
theorem hw_readout_canonical_ceiling (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1))
    (w : List Sym) (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwIWithReadout φ) (L :: (w ++ [R])) (x, y) =
      (x + (if 3 ≤ hwWordNumber w then φ 3 else φ 1), 0) := by
  rw [hw_readout_canonical_eval φ w hw]
  rcases phiR_rigidity φ hmono htR with ⟨h12, htail⟩
  have hpos : 1 ≤ hwWordNumber w := hw_number_positive w hw 1 (by omega)
  by_cases hhi : 3 ≤ hwWordNumber w
  · rw [ite_eq_left hhi, htail (hwWordNumber w) hhi]
  · rw [ite_eq_right hhi]
    have hsmall : hwWordNumber w = 1 ∨ hwWordNumber w = 2 := by omega
    rcases hsmall with heq | heq <;> simp [heq, h12]

theorem hw_readout_canonical_strict_iff (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1))
    (u v : List Sym) (hu : ∀ s ∈ u, IsDigitHW s)
    (hv : ∀ s ∈ v, IsDigitHW s) (x y : Nat) :
    hwLt (evalLR (hwIWithReadout φ) (L :: (u ++ [R])) (x, y))
         (evalLR (hwIWithReadout φ) (L :: (v ++ [R])) (x, y)) ↔
    hwWordNumber u ≤ 2 ∧ 3 ≤ hwWordNumber v ∧ φ 1 < φ 3 := by
  rw [hw_readout_canonical_ceiling φ hmono htR u hu,
      hw_readout_canonical_ceiling φ hmono htR v hv]
  have h13 : φ 1 ≤ φ 3 := hmono 1 3 (by omega)
  by_cases hu3 : 3 ≤ hwWordNumber u <;>
    by_cases hv3 : 3 ≤ hwWordNumber v <;>
    simp [hwLt, hu3, hv3] <;> omega

theorem hw_readout_four_to_two_strict_iff (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) (p : Nat × Nat) :
    hwLt (evalLR (hwIWithReadout φ) [L, f, R] p)
         (evalLR (hwIWithReadout φ) [L, f, f, R] p) ↔ φ 1 < φ 3 := by
  rcases p with ⟨x, y⟩
  have h := hw_readout_canonical_strict_iff φ hmono htR [f] [f, f]
    (by intro s hs; simp at hs; subst s; trivial)
    (by intro s hs; simp at hs; subst s; trivial) x y
  simpa [hwWordNumber, hwNumber, hwDigitAction] using h



-- Positive-input variant only: this is not a globally compatible interpretation.

/-- Readout with separate values for positive states 1, 2, and all states ≥3. -/
def positivePhiR (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n = 2 then 1 else 2

theorem positivePhiR_mono : ReadoutMonotone positivePhiR := by
  intro a b hab
  by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1 <;>
    by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2 <;>
    simp [positivePhiR, ha1, hb1, ha2, hb2] <;> omega

theorem positivePhiR_tR (y : Nat) (hy : 1 ≤ y) :
    positivePhiR (3 * y + 2) ≤ positivePhiR (2 * y + 1) := by
  have htail : ∀ n, 3 ≤ n → positivePhiR n = positivePhiR 3 := by
    intro n hn
    have hn1 : ¬ n ≤ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    simp [positivePhiR, hn1, hn2]
  exact ((phiR_positive_iff positivePhiR).2 ⟨positivePhiR_mono, htail⟩).2 y hy

def hwPositiveI : Sym → (Nat × Nat) → (Nat × Nat) :=
  hwIWithReadout positivePhiR

/--
  The positive-input variant preserves both HW orders globally, weakly orients
  every original rule at inputs with positive second coordinate, and strictly
  detects both 4→2 and 2→1 in canonical contexts. Its explicit tR violation at
  (0,0) prevents using this as an all-input rule-removal interpretation.
-/
theorem hw_positive_input_model :
    (∀ s, WeakMonoHW (hwPositiveI s)) ∧
    (∀ s, StrictMonoHW (hwPositiveI s)) ∧
    (∀ r ∈ collatzRules, ∀ p, 1 ≤ p.2 →
      hwLe (evalLR hwPositiveI r.2 p) (evalLR hwPositiveI r.1 p)) ∧
    (∀ p, hwLt (evalLR hwPositiveI [L, f, R] p)
                 (evalLR hwPositiveI [L, f, f, R] p)) ∧
    (∀ p, hwLt (evalLR hwPositiveI [L, R] p)
                 (evalLR hwPositiveI [L, f, R] p)) ∧
    ¬ hwLe (evalLR hwPositiveI [d2, R] (0, 0))
           (evalLR hwPositiveI [t, R] (0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : positivePhiR y₁ ≤ positivePhiR y₂ := positivePhiR_mono y₁ y₂ hy
    cases s <;> simp only [hwPositiveI, hwIWithReadout, hwLe] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : positivePhiR y₁ ≤ positivePhiR y₂ := positivePhiR_mono y₁ y₂ hy
    cases s <;> simp only [hwPositiveI, hwIWithReadout, hwLt] <;> omega
  · intro r hr ⟨x, y⟩ hy
    have hfR : positivePhiR y ≤ positivePhiR (2 * y) :=
      positivePhiR_mono y (2 * y) (by omega)
    have htR : positivePhiR (3 * y + 2) ≤ positivePhiR (2 * y + 1) :=
      positivePhiR_tR y hy
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwPositiveI, hwIWithReadout, hwLe] <;> omega
  · intro ⟨x, y⟩
    simp [evalLR, hwPositiveI, hwIWithReadout, hwLt, positivePhiR]
  · intro ⟨x, y⟩
    simp [evalLR, hwPositiveI, hwIWithReadout, hwLt, positivePhiR]
  · simp [evalLR, hwPositiveI, hwIWithReadout, hwLe, positivePhiR]

/-- At the excluded input, tR evaluates to (0,0) but 2R evaluates to (1,0). -/
theorem hw_positive_tR_violation_values :
    evalLR hwPositiveI [t, R] (0, 0) = (0, 0) ∧
    evalLR hwPositiveI [d2, R] (0, 0) = (1, 0) := by
  decide

/-- The two final canonical transitions realize the three readout levels. -/
theorem hw_positive_final_levels (x y : Nat) :
    evalLR hwPositiveI [L, R] (x, y) = (x, 0) ∧
    evalLR hwPositiveI [L, f, R] (x, y) = (x + 1, 0) ∧
    evalLR hwPositiveI [L, f, f, R] (x, y) = (x + 2, 0) := by
  simp [evalLR, hwPositiveI, hwIWithReadout, positivePhiR]


/-
  Pure Lean 4: a barrier for nondecreasing nonnegative digit surcharges.
  These scalar inequalities are the first-coordinate constraints induced by
  seven rules of the Collatz rewriting system in an additive triangular lift.
  No imports, no additional axioms, and no sorry.
-/

theorem triangular_costs_vanish
    (F T A B C : Nat → Nat)
    (hF : ∀ u v, u ≤ v → F u ≤ F v)
    (hT : ∀ u v, u ≤ v → T u ≤ T v)
    (_hA : ∀ u v, u ≤ v → A u ≤ A v)
    (_hB : ∀ u v, u ≤ v → B u ≤ B v)
    (hC : ∀ u v, u ≤ v → C u ≤ C v)
    (hCT : ∀ y, C y ≤ T y)
    (hL0 : T 1 ≤ A 1)
    (hL2 : F 1 + T 2 ≤ C 1)
    (hf2 : ∀ y, B y + F (3 * y + 1) ≤ F y + C (2 * y))
    (hf1 : ∀ y, A y + T (3 * y) ≤ F y + B (2 * y))
    (ht0 : ∀ y, B y + T (3 * y + 1) ≤ T y + A (2 * y + 1))
    (ht2 : ∀ y, C y + T (3 * y + 2) ≤ T y + C (2 * y + 1)) :
    ∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0 := by
  -- The left boundary and tR force the first two T/C values to agree.
  have hF1 : F 1 = 0 := by
    have h1 := hCT 1
    have h2 := hT 1 2 (by omega)
    omega
  have hT2 : T 2 = T 1 := by
    have h1 := hCT 1
    have h2 := hT 1 2 (by omega)
    omega
  have hC1 : C 1 = T 1 := by
    have h1 := hCT 1
    have h2 := hT 1 2 (by omega)
    omega
  have hC2 : C 2 = T 1 := by
    have h1 := hCT 2
    have h2 := hC 1 2 (by omega)
    omega

  -- t2 at 1, 2, 3, 4 propagates a common plateau through argument 14.
  have ht2_1 : C 1 + T 5 ≤ T 1 + C 3 := ht2 1
  have hC3 : C 3 = T 3 := by
    have h1 := hCT 3
    have h2 := hT 3 5 (by omega)
    omega
  have hT5 : T 5 = T 3 := by
    have h1 := hCT 3
    have h2 := hT 3 5 (by omega)
    omega
  have ht2_2 : C 2 + T 8 ≤ T 2 + C 5 := ht2 2
  have hT8 : T 8 = T 3 := by
    have h1 := hCT 5
    have h2 := hT 5 8 (by omega)
    omega
  have hmid8 : ∀ n, 3 ≤ n → n ≤ 8 → T n = T 3 ∧ C n = T 3 := by
    intro n hlo hhi
    have h1 := hT 3 n hlo
    have h2 := hT n 8 hhi
    have h3 := hC 3 n hlo
    have h4 := hCT n
    omega
  have ht2_3 : C 3 + T 11 ≤ T 3 + C 7 := ht2 3
  have hT11 : T 11 = T 3 := by
    have h1 := (hmid8 7 (by omega) (by omega)).2
    have h2 := hT 3 11 (by omega)
    omega
  have ht2_4 : C 4 + T 14 ≤ T 4 + C 9 := ht2 4
  have hT14 : T 14 = T 3 := by
    have h1 := hmid8 4 (by omega) (by omega)
    have h2 := hCT 9
    have h3 := hT 9 11 (by omega)
    have h4 := hT 3 14 (by omega)
    omega
  have hmid14 : ∀ n, 3 ≤ n → n ≤ 14 → T n = T 3 ∧ C n = T 3 := by
    intro n hlo hhi
    have h1 := hT 3 n hlo
    have h2 := hT n 14 hhi
    have h3 := hC 3 n hlo
    have h4 := hCT n
    omega

  -- The remaining local constraints force both initial plateaus to be zero.
  have hf2_2 : B 2 + F 7 ≤ F 2 + C 4 := hf2 2
  have hB2 : B 2 ≤ T 3 := by
    have h1 := hF 2 7 (by omega)
    have h2 := (hmid14 4 (by omega) (by omega)).2
    omega
  have hf1_1 : A 1 + T 3 ≤ F 1 + B 2 := hf1 1
  have hA1 : A 1 = 0 := by omega
  have hT1 : T 1 = 0 := by omega
  have hf2_1 : B 1 + F 4 ≤ F 1 + C 2 := hf2 1
  have hF4 : F 4 = 0 := by omega
  have hB1 : B 1 = 0 := by omega
  have hF3 : F 3 = 0 := by
    have h := hF 3 4 (by omega)
    omega
  have hf2_6 : B 6 + F 19 ≤ F 6 + C 12 := hf2 6
  have hB6 : B 6 ≤ T 3 := by
    have h1 := hF 6 19 (by omega)
    have h2 := (hmid14 12 (by omega) (by omega)).2
    omega
  have hf1_3 : A 3 + T 9 ≤ F 3 + B 6 := hf1 3
  have hA3 : A 3 = 0 := by
    have h := (hmid14 9 (by omega) (by omega)).1
    omega
  have ht0_1 : B 1 + T 4 ≤ T 1 + A 3 := ht0 1
  have hT3 : T 3 = 0 := by
    have h := (hmid14 4 (by omega) (by omega)).1
    omega

  -- Strong induction transports the zero values to every argument.
  have hTzero : ∀ n, T n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n ≤ 3
      · have h := hT n 3 hn
        omega
      · let y := (n - 2) / 2
        have hy : y < n := by dsimp [y]; omega
        have hmid : 2 * y + 1 < n := by dsimp [y]; omega
        have hcover : n ≤ 3 * y + 2 := by dsimp [y]; omega
        have h1 := ih y hy
        have h2 := ih (2 * y + 1) hmid
        have h3 := hCT (2 * y + 1)
        have h4 := ht2 y
        have h5 := hT n (3 * y + 2) hcover
        omega
  have hCzero : ∀ n, C n = 0 := by
    intro n
    have h1 := hCT n
    have h2 := hTzero n
    omega
  have hBzero : ∀ n, B n = 0 := by
    intro n
    have h1 := hf2 n
    have h2 := hCzero (2 * n)
    have h3 := hF n (3 * n + 1) (by omega)
    omega
  have hFzero : ∀ n, F n = 0 := by
    intro n
    induction n with
    | zero =>
      have h := hF 0 1 (by omega)
      omega
    | succ n ih =>
      have h1 := hf2 n
      have h2 := hCzero (2 * n)
      have h3 := hF (n + 1) (3 * n + 1) (by omega)
      omega
  have hAzero : ∀ n, A n = 0 := by
    intro n
    have h1 := hf1 n
    have h2 := hFzero n
    have h3 := hBzero (2 * n)
    omega
  intro n
  exact ⟨hFzero n, hTzero n, hAzero n, hBzero n, hCzero n⟩



-- Translating the scalar barrier back into an actual HW interpretation.

def hwTriangularI (F T A B C ℓ φ : Nat → Nat) :
    Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, y) => (x + ℓ y, 1)
  | f,  (x, y) => (x + F y, 2 * y)
  | t,  (x, y) => (x + T y, 2 * y + 1)
  | d0, (x, y) => (x + A y, 3 * y)
  | d1, (x, y) => (x + B y, 3 * y + 1)
  | d2, (x, y) => (x + C y, 3 * y + 2)
  | R,  (x, y) => (x + φ y, 0)

private theorem hw_triangular_scalar_mono (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s)) :
    (∀ a b, a ≤ b → F a ≤ F b) ∧
    (∀ a b, a ≤ b → T a ≤ T b) ∧
    (∀ a b, a ≤ b → A a ≤ A b) ∧
    (∀ a b, a ≤ b → B a ≤ B b) ∧
    (∀ a b, a ≤ b → C a ≤ C b) ∧
    (∀ a b, a ≤ b → ℓ a ≤ ℓ b) ∧
    (∀ a b, a ≤ b → φ a ≤ φ b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a b hab
  · have h := hweak f (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1
  · have h := hweak t (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1
  · have h := hweak d0 (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1
  · have h := hweak d1 (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1
  · have h := hweak d2 (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1
  · have h := hweak L (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1
  · have h := hweak R (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
    simpa [hwTriangularI] using h.1

/-- Globally weakly compatible triangular lifts cannot accumulate digit surcharges. -/
theorem hw_triangular_digit_costs_vanish (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p)) :
    ∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0 := by
  rcases hw_triangular_scalar_mono F T A B C ℓ φ hweak with
    ⟨hF, hT, hA, hB, hC, _, hφ⟩
  have hCT : ∀ y, C y ≤ T y := by
    intro y
    have h := hrules ([t, R], [d2, R]) (by decide) (0, y)
    have hm := hφ (2 * y + 1) (3 * y + 2) (by omega)
    simp only [evalLR, hwTriangularI, hwLe] at h
    omega
  have hL0 : T 1 ≤ A 1 := by
    have h := hrules ([L, d0], [L, t]) (by decide) (0, 0)
    simp [evalLR, hwTriangularI, hwLe] at h
    omega
  have hL2 : F 1 + T 2 ≤ C 1 := by
    have h := hrules ([L, d2], [L, f, t]) (by decide) (0, 0)
    simp [evalLR, hwTriangularI, hwLe] at h
    omega
  have hf2 : ∀ y, B y + F (3 * y + 1) ≤ F y + C (2 * y) := by
    intro y
    have h := hrules ([f, d2], [d1, f]) (by decide) (0, y)
    simpa [evalLR, hwTriangularI] using h.1
  have hf1 : ∀ y, A y + T (3 * y) ≤ F y + B (2 * y) := by
    intro y
    have h := hrules ([f, d1], [d0, t]) (by decide) (0, y)
    simpa [evalLR, hwTriangularI] using h.1
  have ht0 : ∀ y, B y + T (3 * y + 1) ≤ T y + A (2 * y + 1) := by
    intro y
    have h := hrules ([t, d0], [d1, t]) (by decide) (0, y)
    simpa [evalLR, hwTriangularI] using h.1
  have ht2 : ∀ y, C y + T (3 * y + 2) ≤ T y + C (2 * y + 1) := by
    intro y
    have h := hrules ([t, d2], [d2, t]) (by decide) (0, y)
    simpa [evalLR, hwTriangularI] using h.1
  exact triangular_costs_vanish F T A B C hF hT hA hB hC
    hCT hL0 hL2 hf2 hf1 ht0 ht2

/-- The surviving scalar readout still satisfies the original global plateau theorem. -/
theorem hw_triangular_readout_rigidity (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p)) :
    φ 2 = φ 1 ∧ ∀ n, 3 ≤ n → φ n = φ 3 := by
  rcases hw_triangular_scalar_mono F T A B C ℓ φ hweak with
    ⟨_, _, _, _, _, _, hφ⟩
  have hz := hw_triangular_digit_costs_vanish F T A B C ℓ φ hweak hrules
  have htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1) := by
    intro y
    have h := hrules ([t, R], [d2, R]) (by decide) (0, y)
    have hT := (hz y).2.1
    have hC := (hz y).2.2.2.2
    simpa [evalLR, hwTriangularI, hT, hC] using h.1
  exact phiR_rigidity φ hφ htR

theorem hw_triangular_normal_form (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p)) :
    (∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0) ∧
    (∀ a b, a ≤ b → ℓ a ≤ ℓ b) ∧
    (∀ a b, a ≤ b → φ a ≤ φ b) ∧
    (∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) := by
  rcases hw_triangular_scalar_mono F T A B C ℓ φ hweak with
    ⟨_, _, _, _, _, hℓ, hφ⟩
  have hz := hw_triangular_digit_costs_vanish F T A B C ℓ φ hweak hrules
  refine ⟨hz, hℓ, hφ, ?_⟩
  intro y
  have h := hrules ([t, R], [d2, R]) (by decide) (0, y)
  have hT := (hz y).2.1
  have hC := (hz y).2.2.2.2
  simpa [evalLR, hwTriangularI, hT, hC] using h.1

theorem hw_triangular_zero_cost_compatible (F T A B C ℓ φ : Nat → Nat)
    (hz : ∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0)
    (hℓ : ∀ a b, a ≤ b → ℓ a ≤ ℓ b)
    (hφ : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    (∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s)) ∧
    (∀ s, StrictMonoHW (hwTriangularI F T A B C ℓ φ s)) ∧
    (∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p)) := by
  have hF : ∀ n, F n = 0 := fun n => (hz n).1
  have hT : ∀ n, T n = 0 := fun n => (hz n).2.1
  have hA : ∀ n, A n = 0 := fun n => (hz n).2.2.1
  have hB : ∀ n, B n = 0 := fun n => (hz n).2.2.2.1
  have hC : ∀ n, C n = 0 := fun n => (hz n).2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ' : φ y₁ ≤ φ y₂ := hφ y₁ y₂ hy
    have hℓ' : ℓ y₁ ≤ ℓ y₂ := hℓ y₁ y₂ hy
    cases s <;> simp only [hwTriangularI, hwLe, hF, hT, hA, hB, hC] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ' : φ y₁ ≤ φ y₂ := hφ y₁ y₂ hy
    have hℓ' : ℓ y₁ ≤ ℓ y₂ := hℓ y₁ y₂ hy
    cases s <;> simp only [hwTriangularI, hwLt, hF, hT, hA, hB, hC] <;> omega
  · intro r hr ⟨x, y⟩
    have hfR : φ y ≤ φ (2 * y) := hφ y (2 * y) (by omega)
    have htR' : φ (3 * y + 2) ≤ φ (2 * y + 1) := htR y
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwTriangularI, hwLe, hF, hT, hA, hB, hC] <;> omega

/-- Exact classification; strict monotonicity follows automatically in the surviving family. -/
theorem hw_triangular_weak_compatible_iff (F T A B C ℓ φ : Nat → Nat) :
    ((∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s)) ∧
     (∀ r ∈ collatzRules, ∀ p,
       hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
            (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p))) ↔
    (∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0) ∧
    (∀ a b, a ≤ b → ℓ a ≤ ℓ b) ∧
    (∀ a b, a ≤ b → φ a ≤ φ b) ∧
    (∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) := by
  constructor
  · intro ⟨hweak, hrules⟩
    exact hw_triangular_normal_form F T A B C ℓ φ hweak hrules
  · intro ⟨hz, hℓ, hφ, htR⟩
    have h := hw_triangular_zero_cost_compatible F T A B C ℓ φ hz hℓ hφ htR
    exact ⟨h.1, h.2.2⟩

theorem hw_triangular_compatible_iff (F T A B C ℓ φ : Nat → Nat) :
    ((∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s)) ∧
     (∀ s, StrictMonoHW (hwTriangularI F T A B C ℓ φ s)) ∧
     (∀ r ∈ collatzRules, ∀ p,
       hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
            (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p))) ↔
    (∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0) ∧
    (∀ a b, a ≤ b → ℓ a ≤ ℓ b) ∧
    (∀ a b, a ≤ b → φ a ≤ φ b) ∧
    (∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) := by
  constructor
  · intro ⟨hweak, _, hrules⟩
    exact hw_triangular_normal_form F T A B C ℓ φ hweak hrules
  · intro ⟨hz, hℓ, hφ, htR⟩
    exact hw_triangular_zero_cost_compatible F T A B C ℓ φ hz hℓ hφ htR

private theorem hw_triangular_zero_digit (F T A B C ℓ φ : Nat → Nat)
    (hz : ∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0)
    (s : Sym) (hs : IsDigitHW s) (x y : Nat) :
    hwTriangularI F T A B C ℓ φ s (x, y) = (x, hwDigitAction s y) := by
  have hF := (hz y).1
  have hT := (hz y).2.1
  have hA := (hz y).2.2.1
  have hB := (hz y).2.2.2.1
  have hC := (hz y).2.2.2.2
  cases s <;> simp_all [IsDigitHW, hwTriangularI, hwDigitAction]

private theorem hw_triangular_eval_zero_digits (F T A B C ℓ φ : Nat → Nat)
    (hz : ∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0)
    (w : List Sym) (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwTriangularI F T A B C ℓ φ) w (x, y) = (x, hwNumber w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons s ws ih =>
    have hs : IsDigitHW s := hw s (by simp)
    have hws : ∀ z ∈ ws, IsDigitHW z := fun z hz => hw z (by simp [hz])
    simp only [evalLR, hwNumber]
    rw [hw_triangular_zero_digit F T A B C ℓ φ hz s hs]
    exact ih hws (hwDigitAction s y)

theorem hw_triangular_canonical_eval (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p))
    (w : List Sym) (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwTriangularI F T A B C ℓ φ) (L :: (w ++ [R])) (x, y) =
      (x + ℓ y + φ (hwWordNumber w), 0) := by
  have hz := hw_triangular_digit_costs_vanish F T A B C ℓ φ hweak hrules
  simp only [evalLR, hwTriangularI]
  rw [hw_evalLR_append, hw_triangular_eval_zero_digits F T A B C ℓ φ hz w hw]
  rfl

theorem hw_triangular_canonical_ceiling (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p))
    (w : List Sym) (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwTriangularI F T A B C ℓ φ) (L :: (w ++ [R])) (x, y) =
      (x + ℓ y + (if 3 ≤ hwWordNumber w then φ 3 else φ 1), 0) := by
  rw [hw_triangular_canonical_eval F T A B C ℓ φ hweak hrules w hw]
  rcases hw_triangular_readout_rigidity F T A B C ℓ φ hweak hrules with ⟨h12, htail⟩
  have hpos : 1 ≤ hwWordNumber w := hw_number_positive w hw 1 (by omega)
  by_cases hhi : 3 ≤ hwWordNumber w
  · rw [ite_eq_left hhi, htail (hwWordNumber w) hhi]
  · rw [ite_eq_right hhi]
    have hsmall : hwWordNumber w = 1 ∨ hwWordNumber w = 2 := by omega
    rcases hsmall with heq | heq <;> simp [heq, h12]

theorem hw_triangular_rules_equal_at_zero (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p))
    (r : List Sym × List Sym) (hr : r ∈ collatzRules) :
    evalLR (hwTriangularI F T A B C ℓ φ) r.2 (0, 0) =
    evalLR (hwTriangularI F T A B C ℓ φ) r.1 (0, 0) := by
  have hz := hw_triangular_digit_costs_vanish F T A B C ℓ φ hweak hrules
  have hF : ∀ n, F n = 0 := fun n => (hz n).1
  have hT : ∀ n, T n = 0 := fun n => (hz n).2.1
  have hA : ∀ n, A n = 0 := fun n => (hz n).2.2.1
  have hB : ∀ n, B n = 0 := fun n => (hz n).2.2.2.1
  have hC : ∀ n, C n = 0 := fun n => (hz n).2.2.2.2
  have h12 := (hw_triangular_readout_rigidity F T A B C ℓ φ hweak hrules).1
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalLR, hwTriangularI, hF, hT, hA, hB, hC, h12]

theorem hw_triangular_no_uniform_strict_rule (F T A B C ℓ φ : Nat → Nat)
    (hweak : ∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s))
    (hrules : ∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p)) :
    ∀ r ∈ collatzRules, ¬ (∀ p,
      hwLt (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
           (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p)) := by
  intro r hr hstrict
  have h := hstrict (0, 0)
  rw [hw_triangular_rules_equal_at_zero F T A B C ℓ φ hweak hrules r hr] at h
  exact Nat.lt_irrefl _ h.1




-- Globally compatible shifted encoding: z stores the represented value minus 1.

def shiftedPhiR (z : Nat) : Nat := Nat.min z 2

def hwShiftedIWithReadout (ψ : Nat → Nat) : Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, _) => (x, 0)
  | f,  (x, z) => (x, 2 * z + 1)
  | t,  (x, z) => (x, 2 * z + 2)
  | d0, (x, z) => (x, 3 * z + 2)
  | d1, (x, z) => (x, 3 * z + 3)
  | d2, (x, z) => (x, 3 * z + 4)
  | R,  (x, z) => (x + ψ z, 0)

def hwShiftedI : Sym → (Nat × Nat) → (Nat × Nat) :=
  hwShiftedIWithReadout shiftedPhiR

theorem hw_shifted_readout_family_compatible (ψ : Nat → Nat)
    (hmono : ReadoutMonotone ψ)
    (htR : ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) :
    (∀ s, WeakMonoHW (hwShiftedIWithReadout ψ s)) ∧
    (∀ s, StrictMonoHW (hwShiftedIWithReadout ψ s)) ∧
    (∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR (hwShiftedIWithReadout ψ) r.2 p)
           (evalLR (hwShiftedIWithReadout ψ) r.1 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨hx, hz⟩
    have hψ : ψ z₁ ≤ ψ z₂ := hmono z₁ z₂ hz
    cases s <;> simp only [hwShiftedIWithReadout, hwLe] <;> omega
  · intro s ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨hx, hz⟩
    have hψ : ψ z₁ ≤ ψ z₂ := hmono z₁ z₂ hz
    cases s <;> simp only [hwShiftedIWithReadout, hwLt] <;> omega
  · intro r hr ⟨x, z⟩
    have hfR : ψ z ≤ ψ (2 * z + 1) := hmono z (2 * z + 1) (by omega)
    have htR' : ψ (3 * z + 4) ≤ ψ (2 * z + 2) := htR z
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwShiftedIWithReadout, hwLe] <;> omega

theorem hw_shifted_readout_family_compatible_iff (ψ : Nat → Nat) :
    ((∀ s, WeakMonoHW (hwShiftedIWithReadout ψ s)) ∧
     (∀ s, StrictMonoHW (hwShiftedIWithReadout ψ s)) ∧
     (∀ r ∈ collatzRules, ∀ p,
       hwLe (evalLR (hwShiftedIWithReadout ψ) r.2 p)
            (evalLR (hwShiftedIWithReadout ψ) r.1 p))) ↔
    ReadoutMonotone ψ ∧ (∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) := by
  constructor
  · rintro ⟨hweak, _, hrules⟩
    constructor
    · intro a b hab
      have h := hweak R (0, a) (0, b) ⟨Nat.le_refl 0, hab⟩
      simpa [hwShiftedIWithReadout, hwLe] using h
    · intro z
      have h := hrules ([t, R], [d2, R]) (by decide) (0, z)
      simpa [evalLR, hwShiftedIWithReadout, hwLe] using h
  · rintro ⟨hmono, htR⟩
    exact hw_shifted_readout_family_compatible ψ hmono htR

/-- Unlike the unshifted positive-input variant, every rule is weak globally. -/
theorem hw_shifted_global_model :
    (∀ s, WeakMonoHW (hwShiftedI s)) ∧
    (∀ s, StrictMonoHW (hwShiftedI s)) ∧
    (∀ r ∈ collatzRules, ∀ p,
      hwLe (evalLR hwShiftedI r.2 p) (evalLR hwShiftedI r.1 p)) ∧
    (∀ p, hwLt (evalLR hwShiftedI [L, f, R] p)
                 (evalLR hwShiftedI [L, f, f, R] p)) ∧
    (∀ p, hwLt (evalLR hwShiftedI [L, R] p)
                 (evalLR hwShiftedI [L, f, R] p)) := by
  have hmono : ReadoutMonotone shiftedPhiR := by
    intro a b hab
    simp only [shiftedPhiR, Nat.min_def]
    split <;> split <;> omega
  have htR : ∀ z, shiftedPhiR (3 * z + 4) ≤ shiftedPhiR (2 * z + 2) := by
    intro z
    simp only [shiftedPhiR, Nat.min_def]
    split <;> split <;> omega
  have hfamily := hw_shifted_readout_family_compatible shiftedPhiR hmono htR
  refine ⟨hfamily.1, hfamily.2.1, hfamily.2.2, ?_, ?_⟩
  · intro ⟨x, z⟩
    simp [evalLR, hwShiftedI, hwShiftedIWithReadout, shiftedPhiR, hwLt]
  · intro ⟨x, z⟩
    simp [evalLR, hwShiftedI, hwShiftedIWithReadout, shiftedPhiR, hwLt]

theorem hw_shifted_final_levels (x z : Nat) :
    evalLR hwShiftedI [L, R] (x, z) = (x, 0) ∧
    evalLR hwShiftedI [L, f, R] (x, z) = (x + 1, 0) ∧
    evalLR hwShiftedI [L, f, f, R] (x, z) = (x + 2, 0) := by
  simp [evalLR, hwShiftedI, hwShiftedIWithReadout, shiftedPhiR]

-- Exact ceiling of the shifted family.

private theorem shifted_readout_plateau_aux (ψ : Nat → Nat)
    (hmono : ReadoutMonotone ψ)
    (htR : ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) :
    ∀ k m, 2 ≤ m → m ≤ k + 2 → ψ m = ψ 2 := by
  intro k
  induction k with
  | zero =>
    intro m hlo hhi
    have hm : m = 2 := by omega
    rw [hm]
  | succ k ih =>
    intro m hlo hhi
    by_cases hle : m ≤ k + 2
    · exact ih m hlo hle
    · have hm : m = k + 3 := by omega
      rw [hm]
      have hy_lo : 2 ≤ 2 * (k / 2) + 2 := by omega
      have hy_hi : 2 * (k / 2) + 2 ≤ k + 2 := by omega
      have hy_cov : k + 3 ≤ 3 * (k / 2) + 4 := by omega
      have h1 : ψ 2 ≤ ψ (k + 3) := hmono 2 (k + 3) (by omega)
      have h2 : ψ (k + 3) ≤ ψ (3 * (k / 2) + 4) := hmono (k + 3) _ hy_cov
      have h3 : ψ (3 * (k / 2) + 4) ≤ ψ (2 * (k / 2) + 2) := htR (k / 2)
      have h4 : ψ (2 * (k / 2) + 2) = ψ 2 := ih _ hy_lo hy_hi
      omega

theorem shifted_readout_iff (ψ : Nat → Nat) :
    (ReadoutMonotone ψ ∧ ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) ↔
    (ReadoutMonotone ψ ∧ ∀ n, 2 ≤ n → ψ n = ψ 2) := by
  constructor
  · rintro ⟨hmono, htR⟩
    refine ⟨hmono, ?_⟩
    intro n hn
    exact shifted_readout_plateau_aux ψ hmono htR (n - 2) n hn (by omega)
  · rintro ⟨hmono, htail⟩
    refine ⟨hmono, ?_⟩
    intro z
    rw [htail (3 * z + 4) (by omega), htail (2 * z + 2) (by omega)]
    exact Nat.le_refl _

/-- The shifted readout admits independent ordered values at 0, 1, and ≥2. -/
def ShiftedThreeLevelReadout (a b c n : Nat) : Nat :=
  if n = 0 then a else if n = 1 then b else c

theorem shifted_readout_classification (ψ : Nat → Nat) :
    (ReadoutMonotone ψ ∧ ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) ↔
    ∃ a b c : Nat, a ≤ b ∧ b ≤ c ∧
      ∀ n, ψ n = ShiftedThreeLevelReadout a b c n := by
  constructor
  · intro h
    rcases (shifted_readout_iff ψ).1 h with ⟨hmono, htail⟩
    refine ⟨ψ 0, ψ 1, ψ 2, hmono 0 1 (by omega), hmono 1 2 (by omega), ?_⟩
    intro n
    by_cases hn0 : n = 0
    · subst n
      simp [ShiftedThreeLevelReadout]
    · by_cases hn1 : n = 1
      · subst n
        simp [ShiftedThreeLevelReadout]
      · have ht := htail n (by omega)
        simpa [ShiftedThreeLevelReadout, hn0, hn1] using ht
  · rintro ⟨a, b, c, hab, hbc, hval⟩
    apply (shifted_readout_iff ψ).2
    constructor
    · intro u v huv
      rw [hval u, hval v]
      by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;>
        by_cases hu1 : u = 1 <;> by_cases hv1 : v = 1 <;>
        simp [ShiftedThreeLevelReadout, hu0, hv0, hu1, hv1] <;> omega
    · intro n hn
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      rw [hval n, hval 2]
      simp [ShiftedThreeLevelReadout, hn0, hn1]

/-- Even after shifting the representation, only the fR rule can be strict. -/
theorem hw_shifted_other_rules_equal (ψ : Nat → Nat)
    (hmono : ReadoutMonotone ψ)
    (htR : ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2))
    (r : List Sym × List Sym) (hr : r ∈ collatzRules)
    (hne : r ≠ ([f, R], [R])) (p : Nat × Nat) :
    evalLR (hwShiftedIWithReadout ψ) r.2 p =
    evalLR (hwShiftedIWithReadout ψ) r.1 p := by
  rcases p with ⟨x, z⟩
  have hnum : ψ (3 * z + 4) = ψ (2 * z + 2) := by
    have hlo := hmono (2 * z + 2) (3 * z + 4) (by omega)
    have hhi := htR z
    omega
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    simp only [evalLR, hwShiftedIWithReadout, hnum] <;> (congr 1 <;> omega)

/-- The two possible fR drops correspond to original values 2→1 and 4→2. -/
theorem hw_shifted_fR_strict_iff (ψ : Nat → Nat)
    (hmono : ReadoutMonotone ψ)
    (htR : ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) (x z : Nat) :
    hwLt (evalLR (hwShiftedIWithReadout ψ) [R] (x, z))
         (evalLR (hwShiftedIWithReadout ψ) [f, R] (x, z)) ↔
    (z = 0 ∧ ψ 0 < ψ 1) ∨ (z = 1 ∧ ψ 1 < ψ 2) := by
  have htail := ((shifted_readout_iff ψ).1 ⟨hmono, htR⟩).2
  simp only [evalLR, hwShiftedIWithReadout, hwLt]
  by_cases hz0 : z = 0
  · subst z
    simp
  · by_cases hz1 : z = 1
    · subst z
      have h3 := htail 3 (by omega)
      simp [h3]
    · have hz2 : 2 ≤ z := by omega
      have h2z : 2 ≤ 2 * z + 1 := by omega
      rw [htail z hz2, htail (2 * z + 1) h2z]
      simp [hz0, hz1]

theorem hw_shifted_rule_strict_iff (ψ : Nat → Nat)
    (hmono : ReadoutMonotone ψ)
    (htR : ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2))
    (r : List Sym × List Sym) (hr : r ∈ collatzRules) (x z : Nat) :
    hwLt (evalLR (hwShiftedIWithReadout ψ) r.2 (x, z))
         (evalLR (hwShiftedIWithReadout ψ) r.1 (x, z)) ↔
    r = ([f, R], [R]) ∧
      ((z = 0 ∧ ψ 0 < ψ 1) ∨ (z = 1 ∧ ψ 1 < ψ 2)) := by
  by_cases heq : r = ([f, R], [R])
  · subst r
    simpa using hw_shifted_fR_strict_iff ψ hmono htR x z
  · have hsame := hw_shifted_other_rules_equal ψ hmono htR r hr heq (x, z)
    rw [hsame]
    simp only [hwLt]
    simp [heq]

/-- The shifted family still cannot uniformly orient any original raw rule strictly. -/
theorem hw_shifted_no_uniform_strict_rule (ψ : Nat → Nat)
    (hmono : ReadoutMonotone ψ)
    (htR : ∀ z, ψ (3 * z + 4) ≤ ψ (2 * z + 2)) :
    ∀ r ∈ collatzRules, ¬ (∀ p,
      hwLt (evalLR (hwShiftedIWithReadout ψ) r.2 p)
           (evalLR (hwShiftedIWithReadout ψ) r.1 p)) := by
  intro r hr hstrict
  have h := (hw_shifted_rule_strict_iff ψ hmono htR r hr 0 2).mp (hstrict (0, 2))
  omega


/- Complete classification of the additive triangular family. -/

theorem hw_triangular_complete_classification (F T A B C ℓ φ : Nat → Nat) :
    ((∀ s, WeakMonoHW (hwTriangularI F T A B C ℓ φ s)) ∧
     (∀ r ∈ collatzRules, ∀ p,
       hwLe (evalLR (hwTriangularI F T A B C ℓ φ) r.2 p)
            (evalLR (hwTriangularI F T A B C ℓ φ) r.1 p))) ↔
    (∀ n, F n = 0 ∧ T n = 0 ∧ A n = 0 ∧ B n = 0 ∧ C n = 0) ∧
    ReadoutMonotone ℓ ∧
    (∃ a b c : Nat, a ≤ b ∧ b ≤ c ∧
      ∀ n, φ n = ThreeLevelReadout a b c n) := by
  rw [hw_triangular_weak_compatible_iff]
  constructor
  · rintro ⟨hz, hℓ, hφ, htR⟩
    exact ⟨hz, hℓ, (phiR_global_iff φ).mp ⟨hφ, htR⟩⟩
  · rintro ⟨hz, hℓ, hform⟩
    have h := (phiR_global_iff φ).mpr hform
    exact ⟨hz, hℓ, h.1, h.2⟩

private theorem hw_shifted_digit_conjugacy (ψ : Nat → Nat) (s : Sym)
    (hs : IsDigitHW s) (x n : Nat) (hn : 1 ≤ n) :
    hwShiftedIWithReadout ψ s (x, n - 1) =
      (x, hwDigitAction s n - 1) := by
  cases s <;> simp_all [IsDigitHW, hwShiftedIWithReadout, hwDigitAction] <;> omega

theorem hw_shifted_eval_digits (ψ : Nat → Nat) (w : List Sym)
    (hw : ∀ s ∈ w, IsDigitHW s) (x n : Nat) (hn : 1 ≤ n) :
    evalLR (hwShiftedIWithReadout ψ) w (x, n - 1) =
      (x, hwNumber w n - 1) := by
  induction w generalizing n with
  | nil => rfl
  | cons s ws ih =>
    have hs : IsDigitHW s := hw s (by simp)
    have hws : ∀ z ∈ ws, IsDigitHW z := fun z hz => hw z (by simp [hz])
    simp only [evalLR, hwNumber]
    rw [hw_shifted_digit_conjugacy ψ s hs x n hn]
    exact ih hws (hwDigitAction s n) (hw_digit_positive s hs n hn)

theorem hw_shifted_canonical_eval (ψ : Nat → Nat) (w : List Sym)
    (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR (hwShiftedIWithReadout ψ) (L :: (w ++ [R])) (x, y) =
      (x + ψ (hwWordNumber w - 1), 0) := by
  change evalLR (hwShiftedIWithReadout ψ) (w ++ [R]) (x, 0) = _
  rw [hw_evalLR_append]
  rw [hw_shifted_eval_digits ψ w hw x 1 (by decide)]
  rfl

theorem hw_shifted_canonical_score (w : List Sym)
    (hw : ∀ s ∈ w, IsDigitHW s) (x y : Nat) :
    evalLR hwShiftedI (L :: (w ++ [R])) (x, y) =
      (x + Nat.min (hwWordNumber w - 1) 2, 0) := by
  exact hw_shifted_canonical_eval shiftedPhiR w hw x y

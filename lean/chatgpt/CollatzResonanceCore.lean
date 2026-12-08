/-
  Collatz resonance attack: checked arithmetic and a conditional certificate interface.

  This file does NOT prove the Collatz conjecture.  It constructs no adaptive
  certificate for shortcut Collatz.  It proves the exact block and center
  identities, exact powers-of-two countdowns over Nat, and certificate soundness.
  The full signed switching valuation trichotomy is explained in the companion
  research note; only its polynomial identity is formalized here.

  Standalone Lean 4: no explicit imports, Mathlib, custom axioms, or proof holes.
-/

/-
  Pure Lean 4: no explicit imports, no Mathlib, no sorry, no custom axioms.

  A soundness interface for adaptive arithmetic certificates.  This file does
  NOT supply a certificate for Collatz.  Its hypotheses require every transfer
  to carry an independently proved decrease in a well-founded relation.
-/
namespace CollatzAdaptive

/-- The shortcut Collatz map, including its harmless extension to zero. -/
def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Finite iteration; no termination of an infinite orbit is assumed. -/
def run (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => run f k (f n)

theorem run_add (f : Nat → Nat) (k j n : Nat) :
    run f (k + j) n = run f j (run f k n) := by
  induction k generalizing n with
  | zero => simp only [Nat.zero_add, run]
  | succ k ih =>
    simpa only [Nat.succ_add, run] using ih (f n)

/-- The affine data for a single branch, before division by two. -/
def branchA (n : Nat) : Nat := if n % 2 = 0 then 1 else 3
def branchB (n : Nat) : Nat := if n % 2 = 0 then 0 else 1

theorem shortcut_affine (n : Nat) :
    2 * shortcut n = branchA n * n + branchB n := by
  unfold shortcut branchA branchB
  split <;> omega

/-- Composition of two exact affine identities, retaining both offsets. -/
theorem affine_compose (x y z a b d A B D : Nat)
    (hxy : d * y = a * x + b) (hyz : D * z = A * y + B) :
    (d * D) * z = (A * a) * x + (A * b + d * B) := by
  calc
    (d * D) * z = d * (D * z) := Nat.mul_assoc d D z
    _ = d * (A * y + B) := by rw [hyz]
    _ = A * (d * y) + d * B := by
      simp only [Nat.mul_add, Nat.mul_left_comm]
    _ = A * (a * x + b) + d * B := by rw [hxy]
    _ = (A * a) * x + (A * b + d * B) := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Exact numerator coefficients of the observed finite parity block. -/
def coefficients : Nat → Nat → Nat × Nat
  | 0, _ => (1, 0)
  | k + 1, n =>
      let c := coefficients k (shortcut n)
      (c.1 * branchA n, c.1 * branchB n + 2 * c.2)

theorem finite_block_affine (k n : Nat) :
    2 ^ k * run shortcut k n =
      (coefficients k n).1 * n + (coefficients k n).2 := by
  induction k generalizing n with
  | zero => simp [run, coefficients]
  | succ k ih =>
    have h := affine_compose n (shortcut n) (run shortcut k (shortcut n))
      (branchA n) (branchB n) 2
      (coefficients k (shortcut n)).1 (coefficients k (shortcut n)).2 (2 ^ k)
      (shortcut_affine n) (ih (shortcut n))
    simpa only [run, coefficients, Nat.pow_succ, Nat.mul_comm 2 (2 ^ k)] using h

/-- The number of odd branches in the actual finite orbit prefix. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCount k (shortcut n) + (if n % 2 = 0 then 0 else 1)

theorem block_multiplier (k n : Nat) :
    (coefficients k n).1 = 3 ^ oddCount k n := by
  induction k generalizing n with
  | zero => simp [coefficients, oddCount]
  | succ k ih =>
    simp only [coefficients, oddCount]
    rw [ih]
    unfold branchA
    split <;> simp [Nat.pow_succ]

/-- The familiar parity-block formula, including its nonnegative offset. -/
theorem parity_block_identity (k n : Nat) :
    2 ^ k * run shortcut k n =
      3 ^ oddCount k n * n + (coefficients k n).2 := by
  rw [finite_block_affine, block_multiplier]

/-- Actual descent is an affine inequality, not only a comparison of slopes. -/
theorem block_descent_iff (k n : Nat) :
    run shortcut k n < n ↔
      3 ^ oddCount k n * n + (coefficients k n).2 < 2 ^ k * n := by
  rw [← parity_block_identity]
  exact (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).symm

/--
  Exact displacement from the rational fixed point of an affine block.
  The signed numerator is E(z) = (A - q) * z + B.  No division or valuation
  hypothesis is needed for this identity.
-/
theorem affine_center_identity (q A B n m : Int)
    (h : q * m = A * n + B) :
    q * ((A - q) * m + B) = A * ((A - q) * n + B) := by
  calc
    q * ((A - q) * m + B) = (A - q) * (q * m) + q * B := by grind
    _ = (A - q) * (A * n + B) + q * B := by rw [h]
    _ = A * ((A - q) * n + B) := by grind

/--
  Exact switch to a second affine center E_j(z) = d * z + b.
  Its correction is K = (A - q) * b - d * B.  This identity records the
  correction explicitly; no sign, noncancellation, or valuation bound follows
  from the identity alone.
-/
theorem affine_center_switch_identity (q A B d b n m : Int)
    (h : q * m = A * n + B) :
    (A - q) * q * (d * m + b) =
      d * A * ((A - q) * n + B) + q * ((A - q) * b - d * B) := by
  calc
    (A - q) * q * (d * m + b) =
        d * (A - q) * (q * m) + (A - q) * q * b := by grind
    _ = d * (A - q) * (A * n + B) + (A - q) * q * b := by rw [h]
    _ = d * A * ((A - q) * n + B) + q * ((A - q) * b - d * B) := by grind

/-- A natural affine block with slope greater than one has no positive fixed point. -/
theorem expanding_block_no_fixedpoint (q A B n m : Nat)
    (h : q * m = A * n + B) (hexpand : q < A) (hn : 0 < n) :
    m ≠ n := by
  intro heq
  subst m
  have hlt : q * n < A * n := Nat.mul_lt_mul_of_pos_right hexpand hn
  omega

/-- Ordinary strong induction turns positive first descent into convergence. -/
theorem converges_of_first_descent (f : Nat → Nat)
    (hdesc : ∀ n, 1 < n → ∃ k, 0 < k ∧ 0 < run f k n ∧ run f k n < n) :
    ∀ n, 0 < n → ∃ k, run f k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · have hlarge : 1 < n := by omega
      obtain ⟨k, _, hpos, hlt⟩ := hdesc n hlarge
      obtain ⟨j, hj⟩ := ih (run f k n) hlt hpos
      exact ⟨k + j, by rw [run_add, hj]⟩

/--
  A recursive certificate may use an unbounded state space.  `Valid n x s`
  says that state `s` certifies eventual first descent below the original
  threshold `n`, starting at current value `x`.

  `advance` must exhibit either actual finite descent, or an exact finite
  orbit transfer to another valid state with smaller independent rank.
  Neither the well-founded relation nor its decrease is supplied by this file.
-/
structure Certificate (f : Nat → Nat) where
  State : Type
  smaller : State → State → Prop
  wellFounded : WellFounded smaller
  Valid : Nat → Nat → State → Prop
  start : ∀ n, 1 < n → ∃ s, Valid n n s
  advance : ∀ n x s, Valid n x s →
    (∃ k, 0 < k ∧ 0 < run f k x ∧ run f k x < n) ∨
    (∃ k s', 0 < k ∧ Valid n (run f k x) s' ∧ smaller s' s)

/-- Every valid state produces a finite positive descent below its threshold. -/
theorem Certificate.descends {f : Nat → Nat} (C : Certificate f)
    (n x : Nat) (s : C.State) (hv : C.Valid n x s) :
    ∃ k, 0 < k ∧ 0 < run f k x ∧ run f k x < n := by
  have h : ∀ s, ∀ x, C.Valid n x s →
      ∃ k, 0 < k ∧ 0 < run f k x ∧ run f k x < n := by
    intro s
    induction s using C.wellFounded.induction with
    | h s ih =>
      intro x hx
      rcases C.advance n x s hx with hexit | htransfer
      · exact hexit
      · obtain ⟨k, s', hk, hvalid, hsmaller⟩ := htransfer
        obtain ⟨j, hj, hpos, hlt⟩ := ih s' hsmaller (run f k x) hvalid
        refine ⟨k + j, by omega, ?_, ?_⟩
        · simpa only [run_add] using hpos
        · simpa only [run_add] using hlt
  exact h s x hv

/-- Generic certificate soundness.  No certificate for Collatz is asserted. -/
theorem Certificate.sound {f : Nat → Nat} (C : Certificate f) :
    ∀ n, 0 < n → ∃ k, run f k n = 1 := by
  apply converges_of_first_descent f
  intro n hn
  obtain ⟨s, hs⟩ := C.start n hn
  exact C.descends n n s hs

/-- The explicit conditional bridge a future Collatz certificate must discharge. -/
theorem collatz_of_certificate (C : Certificate shortcut) :
    ∀ n, 0 < n → ∃ k, run shortcut k n = 1 :=
  C.sound

end CollatzAdaptive


/-
  Pure Lean 4: no explicit imports, Mathlib, custom axioms, or sorry.
  Exact powers of two give a finite countdown for an integral affine loop.
-/

namespace CollatzLoopCountdown

def ExactTwoAdic (n v : Nat) : Prop :=
  ∃ u, u % 2 = 1 ∧ n = 2 ^ v * u

theorem exact_two_adic_positive {n v : Nat} (h : ExactTwoAdic n v) : 0 < n := by
  rcases h with ⟨u, hu, rfl⟩
  exact Nat.mul_pos (Nat.two_pow_pos v) (by omega)

theorem exact_two_adic_unique {n v w : Nat}
    (hv : ExactTwoAdic n v) (hw : ExactTwoAdic n w) : v = w := by
  rcases hv with ⟨u, hu, hn⟩
  rcases hw with ⟨z, hz, hm⟩
  have h : 2 ^ v * u = 2 ^ w * z := hn.symm.trans hm
  clear hn hm
  induction v generalizing w with
  | zero =>
    cases w with
    | zero => rfl
    | succ w =>
      have hmod := congrArg (fun q : Nat => q % 2) h
      simp [Nat.pow_succ', Nat.mul_assoc, hu] at hmod
  | succ v ih =>
    cases w with
    | zero =>
      have hmod := congrArg (fun q : Nat => q % 2) h
      simp [Nat.pow_succ', Nat.mul_assoc, hz] at hmod
    | succ w =>
      have hcancel : 2 ^ v * u = 2 ^ w * z :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          (by simpa only [Nat.pow_succ', Nat.mul_assoc] using h)
      exact congrArg Nat.succ (ih hcancel)

theorem exact_two_adic_exists (n : Nat) (hn : 0 < n) :
    ∃ v, ExactTwoAdic n v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hodd, by simp⟩
    · have heven : n % 2 = 0 := by omega
      have hhalfpos : 0 < n / 2 := by omega
      have hhalflt : n / 2 < n := Nat.div_lt_self hn (by decide)
      rcases ih (n / 2) hhalflt hhalfpos with ⟨v, u, hu, heq⟩
      refine ⟨v + 1, u, hu, ?_⟩
      calc
        n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ v * u) := by rw [heq]
        _ = 2 ^ (v + 1) * u := by simp only [Nat.pow_succ', Nat.mul_assoc]

theorem exact_two_adic_odd_mul {n v A : Nat}
    (hA : A % 2 = 1) (hn : ExactTwoAdic n v) : ExactTwoAdic (A * n) v := by
  rcases hn with ⟨u, hu, rfl⟩
  refine ⟨A * u, ?_, ?_⟩
  · simp [Nat.mul_mod, hA, hu]
  · simp only [Nat.mul_assoc, Nat.mul_comm]

theorem exact_two_adic_pow_mul {n v : Nat} (k : Nat)
    (hn : ExactTwoAdic n v) : ExactTwoAdic (2 ^ k * n) (k + v) := by
  rcases hn with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by simp only [Nat.pow_add, Nat.mul_assoc]⟩

/-- Multiplication by an odd number cannot replenish a consumed power of two. -/
theorem factor_countdown {source target A k v : Nat}
    (htransfer : 2 ^ k * target = A * source)
    (hA : A % 2 = 1)
    (hsource : ExactTwoAdic source (k + v)) : ExactTwoAdic target v := by
  rcases hsource with ⟨u, hu, hsource⟩
  refine ⟨A * u, by simp [Nat.mul_mod, hA, hu], ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
  rw [htransfer, hsource, Nat.pow_add]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Any integral transfer consumes at most the source's exact exponent. -/
theorem factor_countdown_exact {source target A k e : Nat}
    (htransfer : 2 ^ k * target = A * source)
    (hA : A % 2 = 1)
    (hsource : ExactTwoAdic source e) :
    ∃ v, ExactTwoAdic target v ∧ e = k + v := by
  have hsourcepos := exact_two_adic_positive hsource
  have hApos : 0 < A := by omega
  have hproductpos : 0 < A * source := Nat.mul_pos hApos hsourcepos
  have htargetpos : 0 < target := by
    by_cases hzero : target = 0
    · rw [hzero, Nat.mul_zero] at htransfer
      omega
    · omega
  rcases exact_two_adic_exists target htargetpos with ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  have hleft := exact_two_adic_pow_mul k hv
  have hright := exact_two_adic_odd_mul hA hsource
  rw [htransfer] at hleft
  exact exact_two_adic_unique hright hleft

/-- A fixed loop of length k can repeat only while its valuation budget lasts. -/
theorem repeated_factor_budget {source target A k r e : Nat}
    (htransfer : 2 ^ (k * r) * target = A * source)
    (hA : A % 2 = 1)
    (hsource : ExactTwoAdic source e) : k * r ≤ e := by
  rcases factor_countdown_exact htransfer hA hsource with ⟨v, _, he⟩
  omega

theorem repeated_power_budget {source target A k r e : Nat}
    (htransfer : 2 ^ (k * r) * target = A ^ r * source)
    (hA : A % 2 = 1)
    (hsource : ExactTwoAdic source e) : k * r ≤ e := by
  apply repeated_factor_budget htransfer _ hsource
  simp [Nat.pow_mod, hA]

/-- Positive integral states cannot follow the same factor transfer forever. -/
theorem no_infinite_factor_transfer (E : Nat → Nat) (A k : Nat)
    (hk : 0 < k) (hA : A % 2 = 1) (hstart : 0 < E 0)
    (htransfer : ∀ j, 2 ^ k * E (j + 1) = A * E j) : False := by
  have haux : ∀ e, ∀ F : Nat → Nat, ExactTwoAdic (F 0) e →
      (∀ j, 2 ^ k * F (j + 1) = A * F j) → False := by
    intro e
    induction e using Nat.strongRecOn with
    | ind e ih =>
      intro F hseed hstep
      rcases factor_countdown_exact (hstep 0) hA hseed with ⟨v, hv, he⟩
      exact ih v (by omega) (fun j => F (j + 1)) hv (fun j => hstep (j + 1))
  rcases exact_two_adic_exists (E 0) hstart with ⟨e, he⟩
  exact haux e E he htransfer

end CollatzLoopCountdown

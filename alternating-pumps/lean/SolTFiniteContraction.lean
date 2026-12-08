import SolTPumpBridge

namespace SolTFiniteContraction

open PowerCliqueWQO RLPumpBridge
universe u

abbrev State (A : Type u) := Nat × A × Nat

def hwLe {A : Type u} (auxLE : A → A → Prop) (p q : State A) : Prop :=
  p.1 ≤ q.1 ∧ auxLE p.2.1 q.2.1 ∧ p.2.2 ≤ q.2.2

def hwLt {A : Type u} (auxLE : A → A → Prop) (p q : State A) : Prop :=
  p.1 < q.1 ∧ auxLE p.2.1 q.2.1 ∧ p.2.2 ≤ q.2.2

/-- A strict HW map is inflationary on the first coordinate along every fiber. -/
theorem first_inflation {A : Type u} (auxLE : A → A → Prop)
    (auxRefl : ∀ a, auxLE a a) (g : State A → State A)
    (mono : ∀ p q, hwLt auxLE p q → hwLt auxLE (g p) (g q))
    (p : State A) : p.1 ≤ (g p).1 := by
  obtain ⟨x, a, z⟩ := p
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih =>
    have h := (mono (x, a, z) (x + 1, a, z)
      ⟨Nat.lt_succ_self x, auxRefl a, Nat.le_refl z⟩).1
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih h)

private theorem last_zero {A : Type u} (auxLE : A → A → Prop)
    (auxRefl : ∀ a, auxLE a a) (g : State A → State A)
    (mono : ∀ p q, hwLe auxLE p q → hwLe auxLE (g p) (g q))
    (contracts : ∀ p, 0 < p.2.2 → (g p).2.2 < p.2.2)
    (p : State A) (hp : p.2.2 = 0) : (g p).2.2 = 0 := by
  obtain ⟨x, a, z⟩ := p
  change z = 0 at hp
  subst z
  have h := (mono (x, a, 0) (x, a, 1)
    ⟨Nat.le_refl x, auxRefl a, Nat.zero_le 1⟩).2.2
  have h₁ := contracts (x, a, 1) (Nat.zero_lt_succ 0)
  change (g (x, a, 1)).2.2 < 1 at h₁
  omega

private theorem last_countdown {A : Type u} (g : State A → State A)
    (zero : ∀ p, p.2.2 = 0 → (g p).2.2 = 0)
    (contracts : ∀ p, 0 < p.2.2 → (g p).2.2 < p.2.2)
    (j : Nat) (p : State A) : (iter g j p).2.2 ≤ p.2.2 - j := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    let q := iter g j p
    have hq : q.2.2 ≤ p.2.2 - j := ih
    change (g q).2.2 ≤ p.2.2 - (j + 1)
    by_cases hz : 0 < q.2.2
    · have h := contracts q hz
      omega
    · rw [zero q (by omega)]
      exact Nat.zero_le _

/-- Bounded contraction in the last coordinate and inflation in the middle
coordinate force the right-to-left comparison after `B + 1` iterations of `t`. -/
theorem no_uniform_rule {A : Type u} [Nonempty A] (auxLE : A → A → Prop)
    (auxRefl : ∀ a, auxLE a a)
    (auxTrans : ∀ {a b c}, auxLE a b → auxLE b c → auxLE a c)
    (I : Sym → State A → State A)
    (mono : Preserves (hwLe auxLE) I) (strictMono : Preserves (hwLt auxLE) I)
    (weak : WeakRulesRL (hwLe auxLE) I)
    (B : Nat) (bounded : ∀ p, (I .t p).2.2 ≤ B)
    (contracts : ∀ p, 0 < p.2.2 → (I .t p).2.2 < p.2.2)
    (mid : ∀ p, auxLE p.2.1 (I .t p).2.1) :
    ∀ rule ∈ rules, ¬ ∀ p, hwLt auxLE (evalRL I rule.2 p) (evalRL I rule.1 p) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  letI : Nonempty (State A) := ⟨(0, a, 0)⟩
  have refl : ∀ p, hwLe auxLE p p :=
    fun p => ⟨Nat.le_refl p.1, auxRefl p.2.1, Nat.le_refl p.2.2⟩
  have trans : ∀ {p q r}, hwLe auxLE p q → hwLe auxLE q r → hwLe auxLE p r :=
    fun h k => ⟨Nat.le_trans h.1 k.1, auxTrans h.2.1 k.2.1, Nat.le_trans h.2.2 k.2.2⟩
  have compatible : ∀ {p q}, hwLt auxLE p q → ¬ hwLe auxLE q p :=
    fun h k => Nat.not_le_of_lt h.1 k.1
  have zero := last_zero auxLE auxRefl (I .t) (mono .t) contracts
  have stable (p : State A) : (iter (I .t) (B + 1) p).2.2 = 0 := by
    rw [Nat.add_comm B 1, iter_add]
    change (iter (I .t) B (I .t p)).2.2 = 0
    have h := last_countdown (I .t) zero contracts B (I .t p)
    have hb := bounded p
    omega
  apply SolTPumpBridge.no_uniform_rule (hwLe auxLE) (hwLt auxLE) I
    refl trans compatible mono strictMono weak (B + 1) 1 (by decide)
  intro p
  let q := iter (I .t) (B + 1) p
  change hwLe auxLE q (I .t q)
  refine ⟨first_inflation auxLE auxRefl (I .t) (strictMono .t) q, mid q, ?_⟩
  have hq : q.2.2 = 0 := stable p
  rw [hq]
  exact Nat.zero_le _

#print axioms first_inflation
#print axioms no_uniform_rule

end SolTFiniteContraction

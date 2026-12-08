import Std

/-! A finite dependency graph gives a uniform common stride for all orbits.
Every edge supplies a lower bound. Conversely, comparison of the incoming
coordinates suffices for comparison of an output coordinate. -/

namespace GraphPump

universe u

def iter {X : Type u} (F : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => F (iter F n x)

theorem iter_add {X : Type u} (F : X → X) (m n : Nat) (x : X) :
    iter F (m + n) x = iter F n (iter F m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg F ih

/-- Every cycle length between 1 and d divides this stride. -/
def period : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * period n

theorem period_pos (d : Nat) : 0 < period d := by
  induction d with
  | zero => decide
  | succ d ih => exact Nat.mul_pos (Nat.zero_lt_succ d) ih

theorem dvd_period {k d : Nat} (hk : 0 < k) (hd : k ≤ d) : k ∣ period d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : k = d + 1
    · exact ⟨period d, by simp [h, period]⟩
    · obtain ⟨q, hq⟩ := ih (by omega)
      exact ⟨(d + 1) * q, by simp [period, hq, Nat.mul_left_comm]⟩

private theorem repetition {d : Nat} (s : Nat → Fin d) :
    ∃ a b : Nat, a < b ∧ b ≤ d ∧ s a = s b := by
  apply Classical.byContradiction
  intro hn
  let l := List.ofFn (fun k : Fin (d + 1) => s k.val)
  have nodup : l.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    intro e
    have bd : b ≤ d := Nat.le_of_lt_succ (by simpa only [l, List.length_ofFn] using hb)
    exact hn ⟨a, b, hab, bd, by simpa only [l, List.getElem_ofFn] using e⟩
  have sub : l ⊆ List.finRange d := fun {i} _ => List.mem_finRange i
  have h := nodup.length_le_of_subset sub
  simp only [l, List.length_ofFn, List.length_finRange] at h
  omega

/-- Trace an uncomparable output back in time by one incoming dependency
per step. The path is indexed in forward time. -/
private theorem traceBad {d : Nat} (E : Fin d → Fin d → Prop)
    (bad : Nat → Fin d → Prop)
    (prev : ∀ n j, bad (n + 1) j → ∃ i, E i j ∧ bad n i) :
    ∀ n j, bad n j → ∃ s : Nat → Fin d, s n = j ∧
      (∀ k, k ≤ n → bad k (s k)) ∧ (∀ k, k < n → E (s k) (s (k + 1))) := by
  intro n
  induction n with
  | zero =>
    intro j h
    exact ⟨fun _ => j, rfl, fun k hk => by simpa [show k = 0 by omega] using h,
      fun k hk => by omega⟩
  | succ n ih =>
    intro j h
    obtain ⟨i, e, bi⟩ := prev n j h
    obtain ⟨s, last, bs, es⟩ := ih i bi
    let s' := fun k => if k ≤ n then s k else j
    have out : ¬ n + 1 ≤ n := by omega
    refine ⟨s', by simp only [s', ite_eq_right out], ?_, ?_⟩
    · intro k hk
      by_cases hkn : k ≤ n
      · simpa [s', hkn] using bs k hkn
      · have hk' : k = n + 1 := by omega
        subst k
        simpa only [s', ite_eq_right out] using h
    · intro k hk
      by_cases hkn : k < n
      · simpa [s', Nat.le_of_lt hkn, Nat.succ_le_of_lt hkn] using es k hkn
      · have hk' : k = n := by omega
        subst k
        simpa only [s', ite_eq_left (Nat.le_refl n), ite_eq_right out, last] using e

private theorem walk {X : Type u} {d : Nat} (F : X → X) (v : X → Fin d → Nat)
    {E : Fin d → Fin d → Prop}
    (edge : ∀ i j, E i j → ∀ x, v x i ≤ v (F x) j)
    (s : Nat → Fin d) (a : Nat) (x : X) (len : Nat)
    (es : ∀ k, k < len → E (s (a + k)) (s (a + (k + 1)))) :
    v x (s a) ≤ v (iter F len x) (s (a + len)) := by
  induction len with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (ih fun k hk => es k (by omega))
      (edge _ _ (es n (by omega)) (iter F n x))

private theorem repeatLap {X : Type u} {d : Nat} (F : X → X) (v : X → Fin d → Nat)
    (j : Fin d) (stride : Nat) (lap : ∀ x, v x j ≤ v (iter F stride x) j)
    (q : Nat) (x : X) : v x j ≤ v (iter F (stride * q) x) j := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    rw [Nat.mul_succ, iter_add]
    exact Nat.le_trans ih (lap _)

/-- Uniform comparison on a finite coordinate graph. The conclusion holds
on every starting state, even when the states carry additional information. -/
theorem pump {X : Type u} {d : Nat} (F : X → X) (v : X → Fin d → Nat)
    (E : Fin d → Fin d → Prop)
    (edge : ∀ i j, E i j → ∀ x, v x i ≤ v (F x) j)
    (dep : ∀ x y j, (∀ i, E i j → v x i ≤ v y i) → v (F x) j ≤ v (F y) j)
    (x : X) (j : Fin d) : v (iter F d x) j ≤ v (iter F (d + period d) x) j := by
  apply Classical.byContradiction
  intro fail
  let bad := fun n i => ¬ v (iter F n x) i ≤ v (iter F (n + period d) x) i
  have prev : ∀ n j, bad (n + 1) j → ∃ i, E i j ∧ bad n i := by
    intro n k hk
    apply Classical.byContradiction
    intro hn
    have incoming : ∀ i, E i k → v (iter F n x) i ≤ v (iter F (n + period d) x) i := by
      intro i e
      exact Classical.byContradiction (fun h => hn ⟨i, e, h⟩)
    have hc := dep _ _ k incoming
    apply hk
    simpa only [bad, Nat.succ_add, iter] using hc
  obtain ⟨s, _, bs, es⟩ := traceBad E bad prev d j fail
  obtain ⟨a, b, ab, bd, eq⟩ := repetition s
  have form : a + (b - a) = b := by omega
  have lap : ∀ z, v z (s a) ≤ v (iter F (b - a) z) (s a) := by
    intro z
    have w := walk F v edge s a z (b - a) (fun k hk => es (a + k) (by omega))
    simpa only [form, ← eq] using w
  obtain ⟨q, hq⟩ := dvd_period (k := b - a) (d := d) (by omega) (by omega)
  apply bs a (by omega)
  rw [show a + period d = a + (b - a) * q by rw [hq], iter_add]
  exact repeatLap F v (s a) (b - a) lap q _

end GraphPump

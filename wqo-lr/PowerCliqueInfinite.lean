import PowerCliqueBarrier

namespace PowerCliqueInfinite

open PowerCliqueWQO PowerCliqueBarrier
open PowerCliqueLift (Follows)

/-- Cross-multiplied slope bounds for exponents i and j and an odd block of
length r. The even block has length j-i. -/
def Window (i j r : Nat) : Prop :=
  let A := 3 ^ r
  let Q := 2 ^ (r + (j - i))
  Q < A ∧ Q * (2 ^ j + 1) < A * (2 ^ i + 1) ∧ A * 2 ^ i < Q * 2 ^ j

private theorem cross_trans {a b c A B Q R : Nat}
    (bPos : 0 < b) (qPos : 0 < Q) (bFactorPos : 0 < B)
    (first : Q * b < A * a) (second : R * c < B * b) :
    (Q * R) * c < (A * B) * a := by
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  calc
    (Q * R) * c * b = (R * c) * (Q * b) := by ac_rfl
    _ < (B * b) * (Q * b) := Nat.mul_lt_mul_of_pos_right second (Nat.mul_pos qPos bPos)
    _ < (B * b) * (A * a) := Nat.mul_lt_mul_of_pos_left first (Nat.mul_pos bFactorPos bPos)
    _ = (A * B) * a * b := by ac_rfl

/-- The window composes under addition of the odd block lengths. -/
theorem Window.trans {i j k r s : Nat} (ij : i < j) (jk : j < k)
    (first : Window i j r) (second : Window j k s) : Window i k (r + s) := by
  let A := 3 ^ r
  let B := 3 ^ s
  let Q := 2 ^ (r + (j - i))
  let R := 2 ^ (s + (k - j))
  obtain ⟨qA, lower₁, upper₁⟩ := first
  obtain ⟨rB, lower₂, upper₂⟩ := second
  change Q < A at qA
  change R < B at rB
  have large₃ : Q * R < A * B := calc
    Q * R ≤ A * R := Nat.mul_le_mul_right R (Nat.le_of_lt qA)
    _ < A * B := Nat.mul_lt_mul_of_pos_left rB (Nat.pow_pos (by decide))
  have lower₃ : (Q * R) * (2 ^ k + 1) < (A * B) * (2 ^ i + 1) :=
    cross_trans (Nat.zero_lt_succ (2 ^ j)) (Nat.two_pow_pos _) (Nat.pow_pos (by decide)) lower₁ lower₂
  have upperReverse : (B * A) * 2 ^ i < (R * Q) * 2 ^ k :=
    cross_trans (Nat.two_pow_pos _) (Nat.pow_pos (by decide)) (Nat.two_pow_pos _) upper₂ upper₁
  rw [Nat.mul_comm B A, Nat.mul_comm R Q] at upperReverse
  have qProduct : 2 ^ (r + s + (k - i)) = Q * R := by
    dsimp [Q, R]
    rw [← Nat.pow_add]
    congr 1
    omega
  unfold Window
  rw [Nat.pow_add 3 r s, qProduct]
  exact ⟨large₃, lower₃, upperReverse⟩

private theorem next_window (gaps : SlopeGaps) (i : Nat) (hi : 10 ≤ i) :
    ∃ j r, i < j ∧ 6 ≤ r ∧ Window i j r := by
  obtain ⟨h, r, hpos, hr, gap, epos, elt⟩ := gaps i 1 hi (by decide)
  simp only [Nat.mul_one] at gap epos elt
  refine ⟨i + h, r, by omega, hr, ?_⟩
  have offset : i + h - i = h := by omega
  unfold Window
  rw [offset]
  simp only [Nat.mul_add, Nat.mul_one]
  exact ⟨gap, by omega, by omega⟩

private noncomputable def successor (gaps : SlopeGaps) (i : {i : Nat // 10 ≤ i}) :
    {j : Nat // 10 ≤ j} :=
  let h := next_window gaps i.val i.property
  ⟨Classical.choose h,
   Nat.le_trans i.property (Nat.le_of_lt (Classical.choose_spec (Classical.choose_spec h)).1)⟩

private noncomputable def seq (gaps : SlopeGaps) : Nat → {i : Nat // 10 ≤ i}
  | 0 => ⟨10, Nat.le_refl _⟩
  | n + 1 => successor gaps (seq gaps n)

private theorem adjacent (gaps : SlopeGaps) (n : Nat) :
    (seq gaps n).val < (seq gaps (n + 1)).val ∧
      ∃ r, 6 ≤ r ∧ Window (seq gaps n).val (seq gaps (n + 1)).val r := by
  let h := next_window gaps (seq gaps n).val (seq gaps n).property
  obtain ⟨lt, rest⟩ := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨lt, Classical.choose (Classical.choose_spec h), rest⟩

private theorem pair (gaps : SlopeGaps) (u v : Nat) (uv : u < v) :
    (seq gaps u).val < (seq gaps v).val ∧ ∃ r, 6 ≤ r ∧ Window (seq gaps u).val (seq gaps v).val r := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases same : u = v
    · subst u
      exact adjacent gaps v
    · obtain ⟨uvOrder, r, rLarge, earlier⟩ := ih (by omega)
      obtain ⟨nextOrder, s, _, later⟩ := adjacent gaps v
      exact ⟨Nat.lt_trans uvOrder nextOrder, r + s, by omega,
        earlier.trans uvOrder nextOrder later⟩

private theorem lift_window {i j r : Nat} (hi : 10 ≤ i) (ij : i < j) (hr : 6 ≤ r)
    (window : Window i j r) :
    ∃ a B, r < a ∧ B < 2 ^ a ∧
      Follows (List.replicate r .odd ++ List.replicate (j - i) .even)
        (2 ^ a * 2 ^ i + B) (2 ^ a * 2 ^ j + B) ∧
      ∀ rule ∈ rules, MarkedStep rule (closed (encode (2 ^ a * 2 ^ i + B)))
        (closed (encode (2 ^ a * 2 ^ j + B))) := by
  let v := j - i
  have target : i + v = j := by dsimp [v]; omega
  obtain ⟨gap, lower, upper⟩ := window
  change 2 ^ (r + v) < 3 ^ r at gap
  change 2 ^ (r + v) * (2 ^ j + 1) < 3 ^ r * (2 ^ i + 1) at lower
  change 3 ^ r * 2 ^ i < 2 ^ (r + v) * 2 ^ j at upper
  simp only [Nat.mul_add, Nat.mul_one] at lower
  have epos : 0 < 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i := by
    rw [target]
    omega
  have elt : 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i < 3 ^ r - 2 ^ (r + v) := by
    rw [target]
    omega
  obtain ⟨p, hp, period⟩ := PowerCliquePeriod.existsLiftPeriod r v gap
  obtain ⟨a, aLarge, lifted⟩ := PowerCliqueLift.powerOrbitFromPeriod i v r p r gap epos elt hp period
  dsimp only at lifted
  rw [target] at lifted
  obtain ⟨bound, run⟩ := lifted
  exact ⟨a, _, aLarge, bound, run, fun rule hrule =>
    marked_of_block i a _ r v _ hi hr (by dsimp [v]; omega) (by omega) bound run rule hrule⟩

/-- One infinite sequence of powers of two works for all earlier-to-later
pairs. The witnessed orbit has r odd steps followed by the positive difference
of exponents many even steps. Each rule has a marked rewrite occurrence. -/
theorem infinite_linked_powers (gaps : SlopeGaps) :
    ∃ e : Nat → Nat, (∀ u v, u < v → e u < e v) ∧ ∀ u v, u < v →
      ∃ r a B, 6 ≤ r ∧ r < a ∧ B < 2 ^ a ∧
        Follows (List.replicate r .odd ++ List.replicate (e v - e u) .even)
          (2 ^ a * 2 ^ (e u) + B) (2 ^ a * 2 ^ (e v) + B) ∧
        ∀ rule ∈ rules, MarkedStep rule (closed (encode (2 ^ a * 2 ^ (e u) + B)))
          (closed (encode (2 ^ a * 2 ^ (e v) + B))) := by
  refine ⟨fun n => (seq gaps n).val, fun u v uv => (pair gaps u v uv).1, ?_⟩
  intro u v uv
  obtain ⟨order, r, hr, window⟩ := pair gaps u v uv
  obtain ⟨a, B, aLarge, bound, run, marked⟩ :=
    lift_window (seq gaps u).property order hr window
  exact ⟨r, a, B, hr, aLarge, bound, run, marked⟩

end PowerCliqueInfinite

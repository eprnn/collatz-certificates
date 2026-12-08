import RLPumpBridge
import GraphPump

namespace SupportPeriod

open RLPumpBridge
universe u

/-- All Boolean signatures in dimension d, with the new coordinate first. -/
private def masks : (d : Nat) → List (Fin d → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 => (masks d).map (fun f => Fin.cases false f) ++
              (masks d).map (fun f => Fin.cases true f)

private theorem mem_masks (d : Nat) (f : Fin d → Bool) : f ∈ masks d := by
  induction d with
  | zero =>
    have e : f = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    simp [masks, e]
  | succ d ih =>
    let tail := fun i : Fin d => f i.succ
    have e : Fin.cases (f 0) tail = f := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have h := ih tail
    cases b : f 0 with
    | false =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨tail, h, by simpa [b] using e⟩
    | true =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨tail, h, by simpa [b] using e⟩

private theorem collision {A : Type u} (cover : List A) (seq : Nat → A)
    (contained : ∀ n, seq n ∈ cover) :
    ∃ i j : Nat, i < j ∧ j ≤ cover.length ∧ seq i = seq j := by
  apply Classical.byContradiction
  intro no
  let trace := List.ofFn (fun k : Fin (cover.length+1) => seq k.val)
  have simple : trace.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij eq
    have hj' : j < cover.length+1 := by simpa [trace] using hj
    exact no ⟨i, j, ij, by omega, by simpa only [trace, List.getElem_ofFn] using eq⟩
  have sub : trace ⊆ cover := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact contained i.val
  have card := simple.length_le_of_subset sub
  simp only [trace, List.length_ofFn] at card
  omega

private theorem length_masks (d : Nat) : (masks d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [masks, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- All Boolean signatures in dimension d recur after the same time and
stride, independently of the transition or its starting state. -/
theorem uniform_period_at {X : Type u} {d : Nat} (F : X → X) (σ : X → Fin d → Bool)
    (stable : ∀ x y, σ x = σ y → σ (F x) = σ (F y)) :
    ∀ x, σ (iter F (2^d) x) = σ (iter F (2^d + GraphPump.period (2^d)) x) := by
  let N := 2^d
  intro x
  let s := fun n => σ (iter F n x)
  obtain ⟨a, b, ab, bound, equal⟩ := collision (masks d) s (fun n => mem_masks d (s n))
  rw [length_masks] at bound
  have shift (i j : Nat) (eq : s i = s j) (k : Nat) : s (i+k) = s (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih => exact stable _ _ ih
  let gap := b-a
  have hg : a+gap = b := by dsimp [gap]; omega
  have an : a ≤ N := by dsimp [N]; omega
  have atN : s N = s (N+gap) := by
    have h := shift a b equal (N-a)
    simpa only [show a+(N-a) = N by omega, show b+(N-a) = N+gap by omega] using h
  have repeated (q : Nat) : s N = s (N+gap*q) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have h := shift N (N+gap) atN (gap*q)
      exact ih.trans (by simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_comm gap (gap*q)] using h)
  obtain ⟨q, hq⟩ := GraphPump.dvd_period (k := gap) (d := N)
    (by dsimp [gap]; omega) (by dsimp [gap, N]; omega)
  change s N = s (N + GraphPump.period N)
  rw [hq]
  exact repeated q

/-- A common eventual signature period exists for every compatible transition. -/
theorem uniform_period {X : Type u} {d : Nat} (F : X → X) (σ : X → Fin d → Bool)
    (stable : ∀ x y, σ x = σ y → σ (F x) = σ (F y)) :
    ∃ N P : Nat, 0 < P ∧ ∀ x, σ (iter F N x) = σ (iter F (N+P) x) :=
  ⟨2^d, GraphPump.period (2^d), GraphPump.period_pos _, uniform_period_at F σ stable⟩

end SupportPeriod

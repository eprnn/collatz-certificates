import GraphPump
import SupportPeriod

namespace CutCells

open RLPumpBridge (iter iter_add)

abbrev Vec (d : Nat) := Fin d → Nat

def cap {d : Nat} (C : Nat) (x : Vec d) : Vec d := fun i => min (x i) C

/-- In a single cell, every strict decrease of an output has a decreasing
input coordinate dominated by that output throughout the cell. -/
def Drop {d : Nat} (C : Nat) (F : Vec d → Vec d) : Prop :=
  ∀ x y, cap C x = cap C y → ∀ j, F y j < F x j →
    ∃ i, y i < x i ∧ ∀ z, cap C z = cap C x → z i ≤ F z j

theorem cap_stable {d C : Nat} {F : Vec d → Vec d} (h : Drop C F)
    {x y : Vec d} (same : cap C x = cap C y) : cap C (F x) = cap C (F y) := by
  have saturated {a b : Vec d} (eq : cap C a = cap C b)
      (j : Fin d) (lt : F b j < F a j) : C ≤ F b j := by
    obtain ⟨i, hi, dom⟩ := h a b eq j lt
    have ei := congrFun eq i
    change min (a i) C = min (b i) C at ei
    exact Nat.le_trans (by omega : C ≤ b i) (dom b eq.symm)
  funext j
  change min (F x j) C = min (F y j) C
  by_cases lt : F y j < F x j
  · have := saturated same j lt
    omega
  · by_cases gt : F x j < F y j
    · have := saturated same.symm j gt
      omega
    · omega

theorem drop_comp {d C : Nat} {F G : Vec d → Vec d}
    (hf : Drop C F) (hg : Drop C G) : Drop C (fun x => G (F x)) := by
  intro x y same j decrease
  obtain ⟨k, hk, outer⟩ := hg (F x) (F y) (cap_stable hf same) j decrease
  obtain ⟨i, hi, inner⟩ := hf x y same k hk
  exact ⟨i, hi, fun z hz => Nat.le_trans (inner z hz) (outer (F z) (cap_stable hf hz))⟩

theorem drop_iter {d C : Nat} {F : Vec d → Vec d} (h : Drop C F) (n : Nat) :
    Drop C (iter F n) := by
  induction n with
  | zero => exact fun _ _ _ j hj => ⟨j, hj, fun z _ => Nat.le_refl (z j)⟩
  | succ n ih => exact drop_comp (F := iter F n) (G := F) ih h

/-- The finite list contains a test for every coordinate and every capped value. -/
private def tests (d C : Nat) : List (Fin d × Nat) :=
  (List.finRange d).flatMap (fun i => (List.range (C+1)).map (fun c => (i,c)))

private def signature {d : Nat} (C : Nat) (x : Vec d) (k : Fin (tests d C).length) : Bool :=
  let t := (tests d C).get k
  decide (cap C x t.1 = t.2)

private theorem sig_iff {d C : Nat} {x y : Vec d} :
    signature C x = signature C y ↔ cap C x = cap C y := by
  constructor
  · intro same
    funext i
    have mem : (i,cap C x i) ∈ tests d C := by
      apply List.mem_flatMap.mpr
      exact ⟨i, List.mem_finRange i, List.mem_map.mpr
        ⟨cap C x i, List.mem_range.mpr (by unfold cap; omega), rfl⟩⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp mem
    have e := congrFun same k
    simp only [signature, hk, decide_true] at e
    exact (of_decide_eq_true e.symm).symm
  · intro eq
    funext k
    simp only [signature, eq]

private theorem cell_pump {d C : Nat} {G : Vec d → Vec d} (h : Drop C G)
    (z : Vec d) (recur : cap C (G z) = cap C z) (j : Fin d) :
    iter G d z j ≤ iter G (d + GraphPump.period d) z j := by
  let U := {x : Vec d // cap C x = cap C z}
  let step : U → U := fun t => ⟨G t.val, (cap_stable h t.property).trans recur⟩
  let val : U → Fin d → Nat := fun t => t.val
  let edge := fun (i k : Fin d) => ∀ t : U, val t i ≤ G t.val k
  have dep (x y : U) (k : Fin d) (incoming : ∀ i, edge i k → val x i ≤ val y i) :
      val (step x) k ≤ val (step y) k := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨i, hi, dom⟩ := h x.val y.val (x.property.trans y.property.symm) k lt
    exact Nat.not_le_of_lt hi (incoming i (fun t => dom t.val (t.property.trans x.property.symm)))
  have repr (n : Nat) (t : U) : val (GraphPump.iter step n t) = iter G n t.val := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg G ih
  have p := GraphPump.pump step val edge (fun _ _ dom t => dom t) dep ⟨z,rfl⟩ j
  simpa only [repr] using p

private theorem iter_blocks {X : Type} (f : X → X) (P n : Nat) (x : X) :
    iter (iter f P) n x = iter f (n*P) x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [Nat.succ_mul, iter_add f (n*P) P]
    exact congrArg (iter f P) ih

/-- All initial states admit one comparison after the same transient and stride. -/
theorem uniform_pump {d C : Nat} {F : Vec d → Vec d} (h : Drop C F) :
    ∃ K T : Nat, 0 < T ∧ ∀ x i, iter F K x i ≤ iter F (K+T) x i := by
  obtain ⟨N, P, hp, recurrence⟩ := SupportPeriod.uniform_period F (signature C)
    (fun _ _ e => sig_iff.mpr (cap_stable h (sig_iff.mp e)))
  refine ⟨N+d*P, GraphPump.period d*P, Nat.mul_pos (GraphPump.period_pos d) hp, ?_⟩
  intro x j
  let z := iter F N x
  have eq := (sig_iff.mp (recurrence x)).symm
  rw [iter_add] at eq
  have p := cell_pump (drop_iter h P) z eq j
  rw [iter_blocks, iter_blocks] at p
  have finish : N+d*P+GraphPump.period d*P = N+(d+GraphPump.period d)*P := by
    rw [Nat.add_mul, Nat.add_assoc]
  rw [finish, iter_add, iter_add F N]
  exact p

end CutCells

import CollatzLandZBarriers

/-! Sharp per-rule classification of bare strict comparisons under weak
natural-affine orientation of the W'' core. The two excluded comparisons
are exactly the left and right weak-top barriers, in their respective orders. -/
namespace HybridWppTopSharp
open MatrixBarriers HybridWpp CollatzL
open CollatzL.LSym

abbrev WeakRL {d : Nat} (I : LSym → NatAff d) :=
  ∀ r ∈ wppCoreRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x)

abbrev WeakLR {d : Nat} (I : LSym → NatAff d) :=
  ∀ r ∈ wppCoreRules, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x)

abbrev StrictRL {d : Nat} (hd : 0 < d) (I : LSym → NatAff d) (r : Rule LSym) :=
  ∀ x, natVecGt hd (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x)

abbrev StrictLR {d : Nat} (hd : 0 < d) (I : LSym → NatAff d) (r : Rule LSym) :=
  ∀ x, natVecGt hd (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x)

private def constant (value : Nat) : NatAff 1 := ⟨fun _ _ => 0, fun _ => value⟩

private theorem evalConstant (v : Nat) (x : Fin 1 → Nat) :
    evalNatAff (constant v) x = fun _ => v := by
  funext i
  simp [evalNatAff, constant, finSum_zero]

def witnessRL : LSym → NatAff 1
  | f => constant 2
  | i => constant 1
  | _ => constant 0

def witnessLR : LSym → NatAff 1
  | c0 => constant 2
  | i => constant 1
  | _ => constant 0

theorem witnessRLWeakFull :
    ∀ r ∈ wppRules, ∀ x, natVecGe (evalNatWordRL witnessRL r.1 x) (evalNatWordRL witnessRL r.2 x) := by
  intro r hr x
  simp [wppRules, wppCoreRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rL_Li, rW_fR, rL_fii, rL_i0, rL_f0, rL_L0, evalNatWordRL,
      witnessRL, evalConstant, natVecGe]

theorem witnessLRWeakFull :
    ∀ r ∈ wppRules, ∀ x, natVecGe (evalNatWordLR witnessLR r.1 x) (evalNatWordLR witnessLR r.2 x) := by
  intro r hr x
  simp [wppRules, wppCoreRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rL_Li, rW_fR, rL_fii, rL_i0, rL_f0, rL_L0, evalNatWordLR,
      witnessLR, evalConstant, natVecGe]

theorem witnessRLStrict (r : Rule LSym) (hr : r ∈ wppCoreRules) (other : r ≠ rL_L0) :
    StrictRL (by decide : 0 < 1) witnessRL r := by
  intro x
  simp [wppCoreRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp [rW_fR, evalNatWordRL, witnessRL, evalConstant, natVecGt]
  · simp [rL_fii, evalNatWordRL, witnessRL, evalConstant, natVecGt]
  · simp [rL_i0, evalNatWordRL, witnessRL, evalConstant, natVecGt]
  · simp [rL_f0, evalNatWordRL, witnessRL, evalConstant, natVecGt]
  · exact False.elim (other rfl)

theorem witnessLRStrict (r : Rule LSym) (hr : r ∈ wppCoreRules) (other : r ≠ rW_fR) :
    StrictLR (by decide : 0 < 1) witnessLR r := by
  intro x
  simp [wppCoreRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (other rfl)
  · simp [rL_fii, evalNatWordLR, witnessLR, evalConstant, natVecGt]
  · simp [rL_i0, evalNatWordLR, witnessLR, evalConstant, natVecGt]
  · simp [rL_f0, evalNatWordLR, witnessLR, evalConstant, natVecGt]
  · simp [rL_L0, evalNatWordLR, witnessLR, evalConstant, natVecGt]

/-- In right-to-left evaluation only the left-top core rule is excluded. -/
theorem weakAffineStrictRL_iff (r : Rule LSym) (hr : r ∈ wppCoreRules) :
    (∃ (d : Nat) (hd : 0 < d) (I : LSym → NatAff d), WeakRL I ∧ StrictRL hd I r) ↔
      r ≠ rL_L0 := by
  constructor
  · rintro ⟨d, hd, I, weak, strict⟩ eq
    subst r
    exact hybridWpp_no_leftTop_nat hd I weak strict
  · intro other
    refine ⟨1, by decide, witnessRL, ?_, witnessRLStrict r hr other⟩
    intro rule member x
    exact witnessRLWeakFull rule (List.mem_cons_of_mem _ member) x

/-- In left-to-right evaluation only the right-top core rule is excluded. -/
theorem weakAffineStrictLR_iff (r : Rule LSym) (hr : r ∈ wppCoreRules) :
    (∃ (d : Nat) (hd : 0 < d) (I : LSym → NatAff d), WeakLR I ∧ StrictLR hd I r) ↔
      r ≠ rW_fR := by
  constructor
  · rintro ⟨d, hd, I, weak, strict⟩ eq
    subst r
    exact hybridWpp_no_rightTop_nat hd I weak strict
  · intro other
    refine ⟨1, by decide, witnessLR, ?_, witnessLRStrict r hr other⟩
    intro rule member x
    exact witnessLRWeakFull rule (List.mem_cons_of_mem _ member) x

end HybridWppTopSharp

import UniformSliceThreshold

namespace RLSliceResult
open PowerCliqueWQO
open UniformSliceThreshold

/-- All other symbols can have arbitrary dependence on all coordinates.
Only the unary sections of the binary zero symbol need the growth dichotomy. -/
theorem no_uniform_rule_RL {d : Nat} (I : Sym → Vec d → Vec d)
    (lt : Vec d → Vec d → Prop) (compatible : ∀ {a b}, lt a b → ¬ ∀ j, b j ≤ a j)
    (mono : RLPumpBridge.Preserves (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (strictMono : RLPumpBridge.Preserves lt I)
    (weak : RLPumpBridge.WeakRulesRL (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (slices : SliceDichotomy (I .f)) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (RLPumpBridge.evalRL I rule.2 p)
                              (RLPumpBridge.evalRL I rule.1 p) := by
  obtain ⟨K,T,hT,pump⟩ := uniform_pump (I .f) (mono .f) slices
  exact RLPumpBridge.no_uniform_rule _ lt I (fun _ _ => Nat.le_refl _)
    (fun h₁ h₂ j => Nat.le_trans (h₁ j) (h₂ j)) compatible mono strictMono weak K T hT pump

end RLSliceResult

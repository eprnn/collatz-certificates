import PolyIteration
import SupportPeriod
import PowerCliqueHW

namespace RLPumpResult
open PolyFaces PowerCliqueWQO
open RLPumpBridge (iter)

/-- The transient and stride depend only on the dimension. The same values
work simultaneously for all polynomial maps and starting vectors. -/
theorem dimension_uniform (d : Nat) :
    ∃ K T : Nat, 0 < T ∧ ∀ (F : PMap d) (x : Vec d) (j : Fin d),
      RLPumpBridge.iter (applyMap F) K x j ≤ RLPumpBridge.iter (applyMap F) (K+T) x j := by
  let N := 2 ^ d
  let P := GraphPump.period N
  refine ⟨N+d*P, GraphPump.period d*P,
    Nat.mul_pos (GraphPump.period_pos d) (GraphPump.period_pos N), ?_⟩
  intro F
  exact PolyIteration.pump_from_support F N P
    (SupportPeriod.uniform_period_at (applyMap F) PolyIteration.signature (PolyIteration.sameSupport F))

theorem polynomial_iterate_comparison {d : Nat} (F : PMap d) :
    ∃ K T : Nat, 0 < T ∧ ∀ x : Vec d, ∀ j,
      RLPumpBridge.iter (applyMap F) K x j ≤ RLPumpBridge.iter (applyMap F) (K+T) x j := by
  obtain ⟨N,P,hP,hs⟩ := SupportPeriod.uniform_period (applyMap F) PolyIteration.signature
    (PolyIteration.sameSupport F)
  exact ⟨N+d*P, GraphPump.period d*P, Nat.mul_pos (GraphPump.period_pos d) hP,
    PolyIteration.pump_from_support F N P hs⟩

/-- Only the binary zero symbol is required to have polynomial coordinates. -/
theorem no_uniform_rule_RL {d : Nat} (I : Sym → Vec d → Vec d)
    (F : PMap d) (binaryZero : I .f = applyMap F)
    (lt : Vec d → Vec d → Prop)
    (compatible : ∀ {a b}, lt a b → ¬ ∀ j, b j ≤ a j)
    (mono : RLPumpBridge.Preserves (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (strictMono : RLPumpBridge.Preserves lt I)
    (weak : RLPumpBridge.WeakRulesRL (fun a b : Vec d => ∀ j, a j ≤ b j) I) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (RLPumpBridge.evalRL I rule.2 p)
                              (RLPumpBridge.evalRL I rule.1 p) := by
  obtain ⟨K,T,hT,pump⟩ := polynomial_iterate_comparison F
  apply RLPumpBridge.no_uniform_rule _ lt I (fun _ _ => Nat.le_refl _)
    (fun h₁ h₂ j => Nat.le_trans (h₁ j) (h₂ j)) compatible mono strictMono weak K T hT
  rw [binaryZero]
  exact pump

/-- Hofbauer–Waldmann comparison, with the first coordinate strictly decreasing. -/
theorem no_uniform_rule_HW_RL (d : Nat) (I : Sym → Vec (d+1) → Vec (d+1))
    (F : PMap (d+1)) (binaryZero : I .f = applyMap F)
    (mono : RLPumpBridge.Preserves PowerCliqueHW.weakLE I)
    (strictMono : RLPumpBridge.Preserves PowerCliqueHW.firstLT I)
    (weak : RLPumpBridge.WeakRulesRL PowerCliqueHW.weakLE I) :
    ∀ rule ∈ rules, ¬ ∀ p, PowerCliqueHW.firstLT (RLPumpBridge.evalRL I rule.2 p)
                                  (RLPumpBridge.evalRL I rule.1 p) := by
  apply no_uniform_rule_RL I F binaryZero _ _ mono strictMono weak
  intro a b hab hba
  exact Nat.not_lt_of_ge (hba 0) hab.1

end RLPumpResult

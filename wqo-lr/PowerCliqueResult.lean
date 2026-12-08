import PowerCliqueSlopes
import PowerCliqueBarrier

/- The all-eleven obstruction, with the arithmetic slope gap discharged. -/
namespace PowerCliqueResult
open PowerCliqueWQO
universe u

theorem no_uniform_rule_LR {α : Type u} [Nonempty α]
    (W : WQO α) (I : Sym → α → α) (lt : α → α → Prop)
    (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : WeakMono W I) (strictMono : StrictMono lt I) (weak : WeakRules W I) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (eval I rule.2 p) (eval I rule.1 p) := by
  intro rule hr strict
  exact PowerCliqueBarrier.no_strict_rule PowerCliqueSlopes.slopeGaps
    W I lt compatible mono strictMono weak rule hr strict

end PowerCliqueResult

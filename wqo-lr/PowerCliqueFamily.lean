import PowerCliqueSlopes
import PowerCliqueInfinite

namespace PowerCliqueFamily

open PowerCliqueWQO
open PowerCliqueLift (Follows)

/-- One sequence, chosen before either endpoint, with a genuine common-suffix
trajectory for every increasing pair. All states in each run exceed one. -/
theorem linked_powers :
    ∃ e : Nat → Nat, (∀ u v, u < v → e u < e v) ∧ ∀ u v, u < v →
      ∃ r a B, 6 ≤ r ∧ r < a ∧ B < 2 ^ a ∧
        Follows (List.replicate r .odd ++ List.replicate (e v - e u) .even)
          (2 ^ a * 2 ^ (e u) + B) (2 ^ a * 2 ^ (e v) + B) ∧
        ∀ rule ∈ rules, MarkedStep rule (closed (encode (2 ^ a * 2 ^ (e u) + B)))
          (closed (encode (2 ^ a * 2 ^ (e v) + B))) :=
  PowerCliqueInfinite.infinite_linked_powers PowerCliqueSlopes.slopeGaps

end PowerCliqueFamily

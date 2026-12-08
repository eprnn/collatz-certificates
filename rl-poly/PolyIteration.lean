import PolyFaces
import GraphPump
import RLPumpBridge

namespace PolyIteration
open PolyFaces
open RLPumpBridge (iter)

def signature {d : Nat} (x : Vec d) (i : Fin d) : Bool := decide (0 < x i)

theorem sameSupport {d : Nat} (F : PMap d) (x y : Vec d) (eq : signature x = signature y) :
    signature (applyMap F x) = signature (applyMap F y) := by
  let S := fun i => 0 < x i
  have hx : OnFace S x := fun _ => Iff.rfl
  have hy : OnFace S y := by
    intro i
    have hi := congrFun eq i
    simpa [signature, S] using (Bool.eq_iff_iff.mp hi).symm
  funext i
  change decide (0 < (F i).eval x) = decide (0 < (F i).eval y)
  have he := eval_pos_iff (F i) hx hy
  by_cases h : 0 < (F i).eval x
  · simp [h, he.mp h]
  · have hy0 : (F i).eval y = 0 := by omega
    simp [h, hy0]

theorem poly_iter {d : Nat} (F : PMap d) (P : Nat) (x : Vec d) :
    applyMap (iterMap F P) x = RLPumpBridge.iter (applyMap F) P x := by
  rw [eval_iterMap]
  induction P with
  | zero => rfl
  | succ n ih => exact congrArg (applyMap F) ih

private theorem face_pump {d : Nat} (F : PMap d) (S : Face d)
    (closed : ∀ z, OnFace S z → OnFace S (applyMap F z)) (z : Vec d) (hz : OnFace S z) :
    ∀ j, RLPumpBridge.iter (applyMap F) d z j ≤
         RLPumpBridge.iter (applyMap F) (d+GraphPump.period d) z j := by
  let U := {x : Vec d // OnFace S x}
  let step : U → U := fun t => ⟨applyMap F t.val, closed t.val t.property⟩
  let val : U → Fin d → Nat := fun t => t.val
  have repr : ∀ n (t : U), val (GraphPump.iter step n t) =
       RLPumpBridge.iter (applyMap F) n t.val := by
    intro n t
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (applyMap F) ih
  intro j
  have h := GraphPump.pump step val (Dominates S F) (fun _ _ dom t => dom _ t.property)
    (fun x y k incoming => face_dependency F x.property y.property k incoming) ⟨z,hz⟩ j
  simpa only [repr] using h

private theorem iter_blocks {X : Type} (f : X → X) (P n : Nat) (x : X) :
    RLPumpBridge.iter (RLPumpBridge.iter f P) n x = RLPumpBridge.iter f (n*P) x := by
  induction n with
  | zero => simp [RLPumpBridge.iter]
  | succ n ih =>
    rw [Nat.succ_mul, RLPumpBridge.iter_add f (n*P) P]
    exact congrArg (RLPumpBridge.iter f P) ih

/-- Turn equality of the support masks after a common transient and stride
into a uniform comparison of the integer vector iterates. -/
theorem pump_from_support {d : Nat} (F : PMap d) (N P : Nat)
    (hs : ∀ x, signature (RLPumpBridge.iter (applyMap F) N x) =
               signature (RLPumpBridge.iter (applyMap F) (N+P) x)) (x : Vec d) (j : Fin d) :
    RLPumpBridge.iter (applyMap F) (N+d*P) x j ≤
    RLPumpBridge.iter (applyMap F) (N+d*P+GraphPump.period d*P) x j := by
  let z := RLPumpBridge.iter (applyMap F) N x
  let S : Face d := fun k => 0 < z k
  let G := iterMap F P
  have hz : OnFace S z := fun _ => Iff.rfl
  have hG : applyMap G = RLPumpBridge.iter (applyMap F) P := funext (poly_iter F P)
  have hzG : OnFace S (applyMap G z) := by
    intro k
    have e := congrFun (hs x) k
    rw [RLPumpBridge.iter_add] at e
    simpa [signature,S,z,hG] using (Bool.eq_iff_iff.mp e).symm
  have closed : ∀ y, OnFace S y → OnFace S (applyMap G y) := by
    intro y hy k
    exact (eval_pos_iff (G k) hy hz).trans (hzG k)
  have h := face_pump G S closed z hz j
  rw [hG, iter_blocks, iter_blocks] at h
  have e : N+d*P+GraphPump.period d*P = N+(d+GraphPump.period d)*P := by
    rw [Nat.add_mul, Nat.add_assoc]
  rw [e, RLPumpBridge.iter_add, RLPumpBridge.iter_add (applyMap F) N]
  exact h

end PolyIteration

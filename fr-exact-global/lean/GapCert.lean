import GapCore

namespace Gap

/-- Small dense arrays store finite DFAs. Unreachable indices have a total default. -/
structure Node where
  zero : Nat
  one : Nat
  accepting : Bool
 deriving Inhabited

def tab (nodes : Array Node) (start : Nat := 0) : DFA Nat where
  start := start
  edge i b := let n := nodes.getD i default; if b then n.one else n.zero
  final i := (nodes.getD i default).accepting

def allWords : DFA Nat := ⟨0,fun _ _ => 0,fun _ => true⟩

theorem allWords_run (w : Word) (q : Nat) : allWords.run q w = true := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact ih _

structure Row where
  pre : Pre Nat
  reduced : Nat
  zero : Nat
  one : Nat
 deriving Inhabited

private def getRow (cert : Array Row) (i : Nat) := (cert[i]?).getD default

private def checkEdge (A : DFA (Pre Nat)) (B : DFA Nat) (cert : Array Row)
    (row : Row) (b : Bool) (j : Nat) : Bool :=
  decide (j < cert.size ∧ A.edge row.pre b = (getRow cert j).pre ∧
          B.edge row.reduced b = (getRow cert j).reduced)

private def checkRow (A : DFA (Pre Nat)) (B : DFA Nat) (cert : Array Row) (row : Row) :=
  decide (A.final row.pre = B.final row.reduced) &&
  checkEdge A B cert row false row.zero && checkEdge A B cert row true row.one

/-- A finite reachable bisimulation from the actual preimage to the supplied DFA. -/
def check (D E : DFA Nat) (r : Nat) (cert : Array Row) : Bool :=
  let A := prev D r
  decide (0 < cert.size ∧ (getRow cert 0).pre = A.start ∧ (getRow cert 0).reduced = E.start) &&
  cert.all (checkRow A E cert)

theorem check_sound (D E : DFA Nat) (r : Nat) (cert : Array Row) (h : check D E r cert = true)
    (w : Word) : E.accepts w = (prev D r).accepts w := by
  let A := prev D r
  obtain ⟨hstart, hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h0, ha, he⟩ := of_decide_eq_true hstart
  have atRow (i : Nat) (hi : i < cert.size) : checkRow A E cert (getRow cert i) = true := by
    simpa [getRow, Array.getElem?_eq_getElem hi] using (Array.all_eq_true.mp hr i hi)
  have all (v : Word) (i : Nat) (hi : i < cert.size) :
      E.run (getRow cert i).reduced v = A.run (getRow cert i).pre v := by
    induction v generalizing i with
    | nil =>
      have hf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (atRow i hi)).1).1
      exact (of_decide_eq_true hf).symm
    | cons b v ih =>
      let x := getRow cert i
      let j := if b then x.one else x.zero
      have hj : checkEdge A E cert x b j = true := by
        cases b with
        | false => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (atRow i hi)).1).2
        | true => exact (Bool.and_eq_true_iff.mp (atRow i hi)).2
      obtain ⟨hlt, hap, heq⟩ := of_decide_eq_true hj
      change E.run (E.edge x.reduced b) v = A.run (A.edge x.pre b) v
      rw [heq, hap]
      exact ih j hlt
  unfold DFA.accepts
  rw [← he, ← ha]
  exact all w 0 h0

def Models (D : DFA Nat) (r k : Nat) : Prop := ∀ w, D.accepts w = avoids r k w

theorem matches_zero (r : Nat) : Models allWords r 0 := fun w => allWords_run w _

theorem matches_step {D E : DFA Nat} {r k : Nat} (h : Models D r k)
    (cert : Array Row) (hc : check D E r cert = true) : Models E r (k+1) := by
  intro w
  rw [check_sound _ _ _ _ hc, prev_correct]
  unfold avoids
  cases next r w with
  | none => rfl
  | some v => exact h v

/-- The only accessible state is zero and its acceptance is false. -/
def emptyDFA : DFA Nat := tab #[⟨0,0,false⟩]

theorem emptyDFA_run (w : Word) : emptyDFA.run 0 w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

theorem none_of_matches {r k : Nat} (h : Models emptyDFA r k) (w : Word) :
    avoids r k w = false := (h w).symm.trans (emptyDFA_run w)

end Gap

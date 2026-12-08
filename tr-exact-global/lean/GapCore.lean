import Std

namespace Gap

abbrev Word := List Bool

def digit (b : Bool) : Nat := if b then 1 else 0

def oddBit (n : Nat) : Bool := n % 2 == 1

/-- Canonical binary digits in least-significant-first order. -/
def bits (n : Nat) : Word :=
  if h : n = 0 then [] else oddBit n :: bits (n / 2)
termination_by n
decreasing_by omega

def high (c : Nat) : Word := bits (3+c)

/-- The suffix omits the low one. Its final one is treated as the leading bit. -/
def raw (r c : Nat) : Word → Option Word
  | [] => none
  | [b] => if b && (6+c != r) then some (high c) else none
  | b :: d :: rest =>
    let z := 3 * digit b + c
    if z = r then none else (raw r (z/2) (d::rest)).map (oddBit z :: ·)

def strip : Word → Word
  | [] => []
  | false :: bs => strip bs
  | true :: bs => bs

def next (r : Nat) (w : Word) : Option Word := (raw r 2 w).map strip

def avoids (r : Nat) : Nat → Word → Bool
  | 0, _ => true
  | k+1, w => ((next r w).map (avoids r k)).getD false

structure DFA (α : Type) where
  start : α
  edge : α → Bool → α
  final : α → Bool

def DFA.run (D : DFA α) (s : α) : Word → Bool
  | [] => D.final s
  | b :: w => D.run (D.edge s b) w

def DFA.accepts (D : DFA α) := D.run D.start

structure Core (α : Type) where
  c : Nat
  seen : Bool
  q : α
 deriving DecidableEq, Repr, Inhabited

structure Pre (α : Type) where
  core : Option (Core α)
  last : Bool
 deriving DecidableEq, Repr, Inhabited

/-- Consume an unnormalized output bit, first discarding low zeros and the first one. -/
def emit (D : DFA α) (p : Bool × α) (b : Bool) : Bool × α :=
  if p.1 then (true, D.edge p.2 b) else (b, p.2)

def finish (D : DFA α) (r : Nat) (s : Core α) (b : Bool) : Bool :=
  b && (6+s.c != r) && D.final (((high s.c).foldl (emit D) (s.seen,s.q)).2)

def advance (D : DFA α) (r : Nat) (s : Core α) (b : Bool) : Option (Core α) :=
  let z := 3 * digit b + s.c
  if z = r then none else
    let p := emit D (s.seen,s.q) (oddBit z)
    some ⟨z/2, p.1, p.2⟩

def prev (D : DFA α) (r : Nat) : DFA (Pre α) where
  start := ⟨some ⟨2, false, D.start⟩, false⟩
  edge s b := match s.core with
    | none => ⟨none, false⟩
    | some t => ⟨advance D r t b, finish D r t b⟩
  final := Pre.last

private def obs (D : DFA α) (p : Bool × α) (w : Word) : Bool :=
  D.run p.2 (if p.1 then w else strip w)

private theorem obs_cons (D : DFA α) (p : Bool × α) (b : Bool) (w : Word) :
    obs D p (b::w) = obs D (emit D p b) w := by
  obtain ⟨seen,q⟩ := p
  cases seen <;> cases b <;> rfl

private theorem fold_obs (D : DFA α) (p : Bool × α) (w : Word) :
    D.final ((w.foldl (emit D) p).2) = obs D p w := by
  induction w generalizing p with
  | nil => obtain ⟨seen,q⟩ := p; cases seen <;> rfl
  | cons b w ih => rw [obs_cons, List.foldl_cons, ih]

private theorem dead (D : DFA α) (r : Nat) (w : Word) :
    (prev D r).run ⟨none,false⟩ w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem prev_body (D : DFA α) (r : Nat) (s : Core α) (last b : Bool) (w : Word) :
    (prev D r).run ⟨some s,last⟩ (b::w) =
      ((raw r s.c (b::w)).map (obs D (s.seen,s.q))).getD false := by
  induction w generalizing s last b with
  | nil =>
    change finish D r s b = _
    simp only [finish, raw, fold_obs]
    cases (b && (6+s.c != r)) <;> simp
  | cons d w ih =>
    let z := 3 * digit b + s.c
    let p := emit D (s.seen,s.q) (oddBit z)
    by_cases h : z = r
    · change (prev D r).run ⟨advance D r s b,finish D r s b⟩ (d::w) = _
      simp only [advance, show 3 * digit b + s.c = r from h, ite_true, raw, Option.map_none, Option.getD_none]
      exact dead D r w
    · change (prev D r).run ⟨advance D r s b,finish D r s b⟩ (d::w) = _
      have hn : 3 * digit b + s.c ≠ r := h
      simp only [advance, hn, ite_false, raw]
      rw [ih]
      change ((raw r (z/2) (d::w)).map (obs D p)).getD false =
        (((raw r (z/2) (d::w)).map (oddBit z :: ·)).map (obs D (s.seen,s.q))).getD false
      cases raw r (z/2) (d::w) with
      | none => rfl
      | some v => exact (obs_cons D (s.seen,s.q) (oddBit z) v).symm

theorem prev_correct (D : DFA α) (r : Nat) (w : Word) :
    (prev D r).accepts w = ((next r w).map D.accepts).getD false := by
  cases w with
  | nil => rfl
  | cons b w =>
    change (prev D r).run ⟨some ⟨2,false,D.start⟩,false⟩ (b::w) = _
    rw [prev_body]
    unfold next
    cases raw r 2 (b::w) <;> rfl

end Gap

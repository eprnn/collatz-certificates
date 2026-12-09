/-! The shared alphabet, numeral spellings, and counted H rewrites. -/

namespace CollatzH

inductive Letter
  | L | R | f | t | d0 | d1 | d2
  deriving DecidableEq, Repr

abbrev Word := List Letter
open Letter

/-- The six carry rules, in written order. -/
def carries : List (Word × Word) :=
  [ ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
    ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]) ]

def rightH : List (Word × Word) := [([f, f, R], [d0, R]), ([t, t, t, R], [d2, d2, R])]

def leftH : List (Word × Word) := [([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])]

def rulesH : List (Word × Word) := rightH ++ carries ++ leftH

namespace Pad

def bitValue (b : Bool) : Nat := if b then 1 else 0

def bitLetter (b : Bool) : Letter := if b then t else f

def tritLetter (d : Fin 3) : Letter := if d.val = 0 then d0 else if d.val = 1 then d1 else d2

def bitsWord (bits : List Bool) : Word := bits.map bitLetter

def tritsWord (trits : List (Fin 3)) : Word := trits.map tritLetter

def offsetBits : List Bool → Nat
  | [] => 0
  | b :: bs => bitValue b * 2 ^ bs.length + offsetBits bs

def offsetTrits : List (Fin 3) → Nat
  | [] => 0
  | d :: ds => d.val * 3 ^ ds.length + offsetTrits ds

/-- Big-endian binary spelling of a bounded offset, retaining leading zeros. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => decide (x / 2 ^ n = 1) :: bitsOf n (x % 2 ^ n)

/-- Big-endian ternary spelling of a bounded offset, retaining leading zeros. -/
def tritsOf : Nat → Nat → List (Fin 3)
  | 0, _ => []
  | n + 1, x => ⟨x / 3 ^ n % 3, Nat.mod_lt _ (by decide)⟩ :: tritsOf n (x % 3 ^ n)

def repeatWord {α : Type} : Nat → List α → List α
  | 0, _ => []
  | n + 1, w => w ++ repeatWord n w

inductive Branch
  | a | b
  deriving DecidableEq, BEq, Repr

def Branch.bits : Branch → Nat
  | .a => 2
  | .b => 3

def Branch.trits : Branch → Nat
  | .a => 1
  | .b => 2

def Branch.guard (branch : Branch) (offset : Nat) : Prop :=
  match branch with
  | .a => offset % 4 = 0
  | .b => offset % 8 = 7

def Branch.next (branch : Branch) (offset : Nat) : Nat :=
  match branch with
  | .a => 3 * (offset / 4)
  | .b => 9 * (offset / 8) + 8

def bitWidth : List Branch → Nat
  | [] => 0
  | branch :: rest => branch.bits + bitWidth rest

def tritWidth : List Branch → Nat
  | [] => 0
  | branch :: rest => branch.trits + tritWidth rest

/-- A legal history on natural-number offsets. Guards are checked at every step. -/
inductive Runs : List Branch → Nat → Nat → Prop
  | nil (n : Nat) : Runs [] n n
  | cons {branch rest n m} : branch.guard n → Runs rest (branch.next n) m → Runs (branch :: rest) n m

/-- Carries after the initial sort: move each emission across the remaining bits. -/
def carryCost : List Branch → Nat
  | [] => 0
  | branch :: rest => branch.trits * bitWidth rest + carryCost rest

/-- One step per constructor, with independent exact counts for the three rule classes. -/
inductive Counted : Word → Nat → Nat → Nat → Word → Prop
  | refl (w : Word) : Counted w 0 0 0 w
  | carry (before after : Word) (rule : Word × Word) (member : rule ∈ carries) :
      Counted (before ++ rule.1 ++ after) 1 0 0 (before ++ rule.2 ++ after)
  | ff (pre : Word) : Counted (pre ++ [f, f, R]) 0 1 0 (pre ++ [d0, R])
  | ttt (pre : Word) : Counted (pre ++ [t, t, t, R]) 0 0 1 (pre ++ [d2, d2, R])
  | trans {u v w : Word} {c1 a1 b1 c2 a2 b2 : Nat} :
      Counted u c1 a1 b1 v → Counted v c2 a2 b2 w →
        Counted u (c1 + c2) (a1 + a2) (b1 + b2) w

end Pad
end CollatzH

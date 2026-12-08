import BasinCore

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace GapBasin
open Gap

def d0 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨3, 0, false⟩,
  ⟨3, 3, true⟩,
  ⟨3, 3, false⟩
]

private def c0 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 3, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 4, 7, 8⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 1, 1, 2⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 4, 10, 9⟩,
  ⟨⟨none, false⟩, 4, 7, 7⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 4, 11, 9⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 4, 10, 9⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 4, 11, 9⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 4, 7, 10⟩
]

theorem m0 : GapBasin.Models d0 0 := certified _ _ (by decide) rfl c0 (by decide +kernel)

def d1 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨3, 0, false⟩,
  ⟨3, 3, true⟩,
  ⟨3, 3, false⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 3, 5, 6⟩,
  ⟨⟨none, false⟩, 4, 3, 3⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 1, 1, 2⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 7⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 4, 8, 7⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 4, 8, 7⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 4, 3, 7⟩
]

theorem m1 : GapBasin.Models d1 1 := certified _ _ (by decide) rfl c1 (by decide +kernel)

def d2 : DFA Nat := tab #[
  ⟨1, 1, true⟩,
  ⟨1, 1, false⟩
]

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨none, false⟩, 2, 1, 1⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 1, 3⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 2, 1, 3⟩
]

theorem m2 : GapBasin.Models d2 2 := certified _ _ (by decide) rfl c2 (by decide +kernel)

def d3 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, true⟩,
  ⟨6, 7, false⟩,
  ⟨3, 7, false⟩,
  ⟨6, 7, true⟩,
  ⟨8, 7, false⟩,
  ⟨8, 8, true⟩,
  ⟨8, 8, false⟩
]

private def c3 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 3, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 4, 7, 8⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 1, 1, 2⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 5, 3, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 6, 10, 11⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 7, 12, 8⟩,
  ⟨⟨none, true⟩, 8, 13, 13⟩,
  ⟨⟨some ⟨2, true, 3⟩, true⟩, 8, 14, 15⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 7, 16, 9⟩,
  ⟨⟨some ⟨2, true, 5⟩, true⟩, 8, 14, 15⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 9, 17, 13⟩,
  ⟨⟨none, false⟩, 9, 13, 13⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 9, 16, 18⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 9, 19, 18⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 9, 20, 13⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 9, 20, 13⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 9, 19, 18⟩,
  ⟨⟨some ⟨1, true, 8⟩, false⟩, 9, 20, 18⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 9, 20, 13⟩
]

theorem m3 : GapBasin.Models d3 3 := certified _ _ (by decide) rfl c3 (by decide +kernel)

def d4 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨3, 2, false⟩,
  ⟨3, 3, true⟩,
  ⟨3, 3, false⟩
]

private def c4 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 3, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 4, 7, 8⟩,
  ⟨⟨none, true⟩, 3, 9, 9⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 10, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 4, 11, 12⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 4, 13, 8⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 4, 13, 9⟩,
  ⟨⟨none, false⟩, 4, 9, 9⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 4, 13, 11⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 4, 13, 9⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 4, 11, 12⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 4, 13, 11⟩
]

theorem m4 : GapBasin.Models d4 4 := certified _ _ (by decide) rfl c4 (by decide +kernel)

def d5 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨3, 0, false⟩,
  ⟨4, 4, true⟩,
  ⟨5, 4, false⟩,
  ⟨4, 4, false⟩,
  ⟨4, 6, false⟩,
  ⟨4, 7, true⟩,
  ⟨4, 2, false⟩
]

private def c5 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨none, true⟩, 3, 5, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 4, 6, 7⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 1, 1, 2⟩,
  ⟨⟨none, false⟩, 5, 5, 5⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 6, 8, 9⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 5, 10, 11⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 5, 12, 13⟩,
  ⟨⟨some ⟨1, true, 0⟩, true⟩, 7, 14, 15⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 5, 10, 13⟩,
  ⟨⟨some ⟨2, true, 4⟩, false⟩, 5, 13, 5⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 5, 10, 16⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 5, 10, 11⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 5, 10, 13⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 8, 17, 2⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 5, 18, 11⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 5, 10, 19⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 5, 10, 7⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 5, 13, 5⟩
]

theorem m5 : GapBasin.Models d5 5 := certified _ _ (by decide) rfl c5 (by decide +kernel)

def d6 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, true⟩,
  ⟨6, 5, false⟩,
  ⟨3, 5, false⟩,
  ⟨5, 5, false⟩,
  ⟨5, 7, false⟩,
  ⟨5, 8, false⟩,
  ⟨5, 2, false⟩
]

private def c6 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 3, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 4, 7, 8⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 1, 1, 2⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 5, 3, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 6, 10, 11⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 7, 12, 13⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 6, 14, 15⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 6, 16, 11⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 6, 14, 9⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 6, 17, 11⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 6, 18, 17⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 8, 19, 20⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 6, 14, 17⟩,
  ⟨⟨some ⟨2, true, 4⟩, false⟩, 6, 21, 11⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 6, 22, 11⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 6, 14, 11⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 6, 14, 23⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 6, 24, 17⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 9, 21, 2⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 6, 14, 25⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 6, 14, 26⟩,
  ⟨⟨some ⟨1, true, 7⟩, false⟩, 6, 27, 11⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 6, 12, 17⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 6, 17, 28⟩,
  ⟨⟨some ⟨1, true, 8⟩, false⟩, 6, 19, 11⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 6, 14, 8⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 6, 17, 29⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 6, 17, 6⟩
]

theorem m6 : GapBasin.Models d6 6 := certified _ _ (by decide) rfl c6 (by decide +kernel)

def d7 : DFA Nat := tab #[
  ⟨1, 1, true⟩,
  ⟨1, 1, false⟩
]

private def c7 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 2, 7, 5⟩,
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 2, 1, 2⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 2, 7, 6⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 2, 5, 6⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 2, 7, 5⟩
]

theorem m7 : GapBasin.Models d7 7 := certified _ _ (by decide) rfl c7 (by decide +kernel)

def d8 : DFA Nat := tab #[
  ⟨1, 2, true⟩,
  ⟨2, 0, false⟩,
  ⟨2, 2, false⟩
]

private def c8 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 2, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 3, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 7, 8⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 1, 1, 2⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 3, 3, 6⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 3, 8, 6⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 3, 9, 10⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 3, 9, 6⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 3, 9, 8⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 3, 9, 11⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 3, 8, 2⟩
]

theorem m8 : GapBasin.Models d8 8 := certified _ _ (by decide) rfl c8 (by decide +kernel)

def machine : Nat → DFA Nat
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | 3 => d3
  | 4 => d4
  | 5 => d5
  | 6 => d6
  | 7 => d7
  | _ => d8

theorem models_machine (r : Fin 9) : GapBasin.Models (machine r) r := by
  obtain ⟨r,h⟩ := r
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases e with h|h|h|h|h|h|h|h|h <;> subst r
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · exact m8

abbrev Joint := Fin 26

def jointEdge (s : Joint) (b : Bool) : Joint :=
  if b then #[
  2,
  4,
  6,
  8,
  10,
  8,
  8,
  14,
  13,
  15,
  6,
  8,
  8,
  13,
  17,
  10,
  18,
  19,
  20,
  13,
  22,
  13,
  13,
  13,
  25,
  20
][s] else #[
  1,
  3,
  5,
  7,
  9,
  11,
  12,
  13,
  13,
  3,
  5,
  16,
  13,
  13,
  13,
  9,
  13,
  13,
  13,
  21,
  13,
  23,
  21,
  24,
  13,
  13
][s]

def coord (s : Joint) (r : Fin 9) : Nat :=
  (#[
  #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0
],
  #[
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1
],
  #[
  2,
  2,
  1,
  2,
  2,
  2,
  2,
  1,
  2
],
  #[
  3,
  3,
  1,
  3,
  3,
  3,
  3,
  1,
  2
],
  #[
  0,
  0,
  1,
  0,
  2,
  0,
  0,
  1,
  0
],
  #[
  3,
  3,
  1,
  4,
  3,
  4,
  4,
  1,
  2
],
  #[
  3,
  3,
  1,
  5,
  3,
  4,
  5,
  1,
  2
],
  #[
  3,
  3,
  1,
  6,
  3,
  5,
  6,
  1,
  2
],
  #[
  3,
  3,
  1,
  7,
  3,
  4,
  5,
  1,
  2
],
  #[
  1,
  1,
  1,
  1,
  3,
  1,
  1,
  1,
  1
],
  #[
  2,
  2,
  1,
  2,
  3,
  2,
  2,
  1,
  2
],
  #[
  3,
  3,
  1,
  3,
  3,
  4,
  3,
  1,
  2
],
  #[
  3,
  3,
  1,
  6,
  3,
  4,
  5,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  5,
  1,
  2
],
  #[
  3,
  3,
  1,
  7,
  3,
  6,
  7,
  1,
  2
],
  #[
  0,
  0,
  1,
  0,
  3,
  0,
  0,
  1,
  0
],
  #[
  3,
  3,
  1,
  6,
  3,
  4,
  6,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  7,
  8,
  1,
  2
],
  #[
  3,
  3,
  1,
  7,
  3,
  4,
  7,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  2,
  2,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  8,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  4,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  2,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  3,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  6,
  1,
  2
],
  #[
  3,
  3,
  1,
  8,
  3,
  4,
  7,
  1,
  2
]
][s])[r]!

theorem coord_start : ∀ r : Fin 9, coord 0 r = (machine r).start := by decide +kernel

theorem coord_step : ∀ (s : Joint) (b : Bool) (r : Fin 9),
    coord (jointEdge s b) r = (machine r).edge (coord s r) b := by decide +kernel

def jointRun (s : Joint) : Word → Joint
  | [] => s
  | b::w => jointRun (jointEdge s b) w

theorem joint_correct (s : Joint) (r : Fin 9) (w : Word) :
    (machine r).run (coord s r) w = (machine r).final (coord (jointRun s w) r) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    change (machine r).run ((machine r).edge (coord s r) b) w = _
    rw [← coord_step]; exact ih _

def bit (s : Joint) (r : Fin 9) := (machine r).final (coord s r)

theorem two_flags : ∀ s : Joint, (∃ r : Fin 9, bit s r = true) ↔
    bit s 3 = true ∨ bit s 6 = true := by decide +kernel

theorem flag_stops (r : Fin 9) (w : Word) : bit (jointRun 0 w) r = true ↔ Stops r w := by
  rw [bit, ← joint_correct, coord_start]
  exact models_machine r w

theorem two_rules (w : Word) : (∃ r : Fin 9, Stops r w) ↔ Stops 3 w ∨ Stops 6 w := by
  simpa only [flag_stops, show ((3 : Fin 9) : Nat) = 3 from rfl, show ((6 : Fin 9) : Nat) = 6 from rfl] using two_flags (jointRun 0 w)

end GapBasin

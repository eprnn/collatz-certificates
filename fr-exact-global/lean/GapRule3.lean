import GapCert

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Gap

namespace R3

private theorem m0 : Models allWords 3 0 := matches_zero _

private def d1 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 2, false⟩,
  ⟨1, 2, true⟩,
  ⟨3, 4, false⟩,
  ⟨5, 5, true⟩,
  ⟨5, 5, false⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 5, 2⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 3, 6⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 2, 1, 2⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 1, 3, 2⟩,
  ⟨⟨none, true⟩, 4, 7, 7⟩,
  ⟨⟨none, false⟩, 5, 7, 7⟩
]

private theorem t1 : check allWords d1 3 c1 = true := by decide +kernel

private theorem m1 : Models d1 3 1 :=
  matches_step m0 c1 t1

private def d2 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 2, true⟩,
  ⟨5, 6, false⟩,
  ⟨3, 7, false⟩,
  ⟨8, 6, false⟩,
  ⟨8, 8, true⟩,
  ⟨9, 8, true⟩,
  ⟨8, 8, false⟩,
  ⟨8, 7, false⟩
]

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 8, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 5, 10, 7⟩,
  ⟨⟨none, true⟩, 6, 11, 11⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨2, true, 3⟩, true⟩, 7, 12, 13⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 8, 10, 11⟩,
  ⟨⟨none, false⟩, 8, 11, 11⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 9, 14, 9⟩,
  ⟨⟨some ⟨2, true, 4⟩, false⟩, 8, 15, 16⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 8, 17, 11⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 8, 17, 16⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 8, 15, 16⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 8, 17, 11⟩
]

private theorem t2 : check d1 d2 3 c2 = true := by decide +kernel

private theorem m2 : Models d2 3 2 :=
  matches_step m1 c2 t2

private def d3 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, false⟩,
  ⟨6, 7, false⟩,
  ⟨3, 7, false⟩,
  ⟨6, 5, true⟩,
  ⟨8, 7, false⟩,
  ⟨8, 8, true⟩,
  ⟨8, 8, false⟩
]

private def c3 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 5, 9, 5⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 6, 10, 7⟩,
  ⟨⟨none, true⟩, 7, 11, 11⟩,
  ⟨⟨some ⟨2, true, 3⟩, true⟩, 7, 12, 13⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 6, 14, 8⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 8, 15, 11⟩,
  ⟨⟨none, false⟩, 8, 11, 11⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 8, 16, 17⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 8, 18, 17⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 8, 19, 11⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 8, 20, 11⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 8, 20, 11⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 8, 18, 17⟩,
  ⟨⟨some ⟨1, true, 8⟩, false⟩, 8, 20, 17⟩,
  ⟨⟨some ⟨0, true, 9⟩, false⟩, 8, 20, 11⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 8, 20, 11⟩
]

private theorem t3 : check d2 d3 3 c3 = true := by decide +kernel

private theorem m3 : Models d3 3 3 :=
  matches_step m2 c3 t3

private def d4 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, false⟩,
  ⟨6, 7, false⟩,
  ⟨3, 7, false⟩,
  ⟨3, 8, true⟩,
  ⟨6, 6, false⟩,
  ⟨6, 6, true⟩,
  ⟨6, 8, true⟩
]

private def c4 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 5, 9, 10⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 6, 11, 12⟩,
  ⟨⟨none, true⟩, 7, 12, 12⟩,
  ⟨⟨some ⟨2, true, 3⟩, true⟩, 7, 13, 14⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 3, 15, 8⟩,
  ⟨⟨some ⟨2, true, 5⟩, true⟩, 8, 13, 10⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 6, 16, 12⟩,
  ⟨⟨none, false⟩, 6, 12, 12⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 6, 15, 17⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 6, 18, 17⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 6, 19, 12⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 6, 19, 12⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 6, 18, 17⟩,
  ⟨⟨some ⟨1, true, 8⟩, false⟩, 6, 19, 17⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 6, 19, 12⟩
]

private theorem t4 : check d3 d4 3 c4 = true := by decide +kernel

private theorem m4 : Models d4 3 4 :=
  matches_step m3 c4 t4

private def d5 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, false⟩,
  ⟨6, 7, false⟩,
  ⟨3, 6, false⟩,
  ⟨6, 7, true⟩,
  ⟨6, 6, false⟩,
  ⟨6, 6, true⟩
]

private def c5 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 5, 9, 10⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 6, 11, 12⟩,
  ⟨⟨none, true⟩, 7, 12, 12⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 6, 13, 14⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 6, 15, 8⟩,
  ⟨⟨some ⟨2, true, 5⟩, true⟩, 7, 16, 17⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 6, 18, 12⟩,
  ⟨⟨none, false⟩, 6, 12, 12⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 6, 18, 19⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 6, 13, 19⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 6, 18, 12⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 6, 15, 19⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 6, 13, 17⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 6, 18, 12⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 6, 13, 19⟩
]

private theorem t5 : check d4 d5 3 c5 = true := by decide +kernel

private theorem m5 : Models d5 3 5 :=
  matches_step m4 c5 t5

private def d6 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, false⟩,
  ⟨5, 6, false⟩,
  ⟨3, 5, false⟩,
  ⟨5, 5, false⟩,
  ⟨5, 5, true⟩
]

private def c6 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 5, 9, 10⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 5, 11, 12⟩,
  ⟨⟨none, true⟩, 6, 12, 12⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 5, 13, 14⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 5, 15, 8⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 5, 13, 14⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 5, 15, 12⟩,
  ⟨⟨none, false⟩, 5, 12, 12⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 5, 15, 16⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 5, 13, 16⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 5, 15, 12⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 5, 13, 16⟩
]

private theorem t6 : check d5 d6 3 c6 = true := by decide +kernel

private theorem m6 : Models d6 3 6 :=
  matches_step m5 c6 t6

private def c7 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 0, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 0, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 0, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 0, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 0, 9, 10⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 0, 11, 7⟩,
  ⟨⟨none, false⟩, 0, 7, 7⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 0, 12, 13⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 0, 14, 8⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 0, 12, 10⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 0, 14, 7⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 0, 14, 10⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 0, 12, 10⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 0, 14, 7⟩
]

private theorem t7 : check d6 emptyDFA 3 c7 = true := by decide +kernel

private theorem m7 : Models emptyDFA 3 7 :=
  matches_step m6 c7 t7

theorem upper (w : Word) : avoids 3 7 w = false := none_of_matches m7 w

theorem lower : avoids 3 6 (bits (9/2)) = true := by decide +kernel

end R3

end Gap

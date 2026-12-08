import GapCert

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Gap

namespace R4

private theorem m0 : Models allWords 4 0 := matches_zero _

private def d1 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 4, false⟩,
  ⟨1, 2, true⟩,
  ⟨3, 5, false⟩,
  ⟨6, 6, true⟩,
  ⟨3, 4, true⟩,
  ⟨6, 6, false⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 5, 2⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 3, 6⟩,
  ⟨⟨none, true⟩, 4, 7, 7⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨1, true, 0⟩, true⟩, 5, 3, 4⟩,
  ⟨⟨none, false⟩, 6, 7, 7⟩
]

private theorem t1 : check allWords d1 4 c1 = true := by decide +kernel

private theorem m1 : Models d1 4 1 :=
  matches_step m0 c1 t1

private def d2 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 4, false⟩,
  ⟨5, 2, true⟩,
  ⟨6, 7, false⟩,
  ⟨4, 4, false⟩,
  ⟨4, 8, false⟩,
  ⟨9, 4, false⟩,
  ⟨3, 8, true⟩,
  ⟨4, 4, true⟩,
  ⟨9, 10, false⟩,
  ⟨4, 8, true⟩
]

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 7, 8⟩,
  ⟨⟨none, false⟩, 4, 4, 4⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 5, 9, 10⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 2, 5, 6⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 6, 11, 12⟩,
  ⟨⟨some ⟨1, true, 2⟩, true⟩, 7, 13, 10⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 4, 14, 15⟩,
  ⟨⟨none, true⟩, 8, 4, 4⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 9, 11, 16⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 4, 14, 4⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 3, 7, 8⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 4, 14, 15⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 4, 14, 4⟩,
  ⟨⟨some ⟨1, true, 5⟩, true⟩, 10, 9, 10⟩
]

private theorem t2 : check d1 d2 4 c2 = true := by decide +kernel

private theorem m2 : Models d2 4 2 :=
  matches_step m1 c2 t2

private def d3 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 4, false⟩,
  ⟨4, 5, false⟩,
  ⟨6, 7, false⟩,
  ⟨4, 4, false⟩,
  ⟨4, 5, true⟩,
  ⟨8, 4, false⟩,
  ⟨9, 4, true⟩,
  ⟨10, 11, false⟩,
  ⟨4, 7, false⟩,
  ⟨12, 4, false⟩,
  ⟨4, 4, true⟩,
  ⟨12, 11, false⟩
]

private def c3 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 7, 8⟩,
  ⟨⟨none, false⟩, 4, 4, 4⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 9, 4⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 5, 10, 6⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 6, 11, 12⟩,
  ⟨⟨some ⟨1, true, 2⟩, true⟩, 7, 13, 4⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 4, 9, 12⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 4, 14, 4⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 8, 15, 16⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 4, 9, 4⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 9, 17, 8⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 4, 9, 12⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 10, 18, 12⟩,
  ⟨⟨some ⟨1, true, 7⟩, true⟩, 11, 14, 4⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 4, 9, 19⟩,
  ⟨⟨some ⟨0, true, 9⟩, false⟩, 12, 18, 20⟩,
  ⟨⟨some ⟨1, true, 8⟩, false⟩, 4, 9, 4⟩,
  ⟨⟨some ⟨1, true, 10⟩, true⟩, 11, 14, 4⟩
]

private theorem t3 : check d2 d3 4 c3 = true := by decide +kernel

private theorem m3 : Models d3 4 3 :=
  matches_step m2 c3 t3

private def d4 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 2, false⟩,
  ⟨2, 2, false⟩,
  ⟨2, 4, false⟩,
  ⟨3, 2, true⟩
]

private def c4 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 7, 8⟩,
  ⟨⟨none, false⟩, 2, 4, 4⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 2, 9, 4⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 2, 10, 11⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 2, 12, 10⟩,
  ⟨⟨some ⟨1, true, 2⟩, true⟩, 4, 13, 4⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 2, 9, 10⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 2, 9, 4⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 2, 10, 11⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 2, 14, 15⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 3, 9, 16⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 2, 17, 10⟩,
  ⟨⟨some ⟨1, true, 7⟩, false⟩, 2, 9, 4⟩,
  ⟨⟨some ⟨1, true, 5⟩, true⟩, 4, 13, 4⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 2, 18, 19⟩,
  ⟨⟨some ⟨0, true, 10⟩, false⟩, 2, 20, 10⟩,
  ⟨⟨some ⟨1, true, 11⟩, false⟩, 2, 9, 4⟩,
  ⟨⟨some ⟨0, true, 12⟩, false⟩, 2, 20, 19⟩
]

private theorem t4 : check d3 d4 4 c4 = true := by decide +kernel

private theorem m4 : Models d4 4 4 :=
  matches_step m3 c4 t4

private def c5 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 0, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 0, 5, 6⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 0, 7, 8⟩,
  ⟨⟨none, false⟩, 0, 4, 4⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 0, 9, 4⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 0, 8, 6⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 0, 10, 8⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 0, 9, 4⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 0, 9, 8⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 0, 9, 11⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 0, 9, 4⟩
]

private theorem t5 : check d4 emptyDFA 4 c5 = true := by decide +kernel

private theorem m5 : Models emptyDFA 4 5 :=
  matches_step m4 c5 t5

theorem upper (w : Word) : avoids 4 5 w = false := none_of_matches m5 w

theorem lower : avoids 4 4 (bits (9/2)) = true := by decide +kernel

end R4

end Gap

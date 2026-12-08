import GapCert

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Gap

namespace R6

private theorem m0 : Models allWords 6 0 := matches_zero _

private def d1 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 2, false⟩,
  ⟨1, 2, true⟩,
  ⟨3, 1, false⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 5, 2⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 3, 5⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 2, 1, 2⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 1, 3, 2⟩
]

private theorem t1 : check allWords d1 6 c1 = true := by decide +kernel

private theorem m1 : Models d1 6 1 :=
  matches_step m0 c1 t1

private def d2 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 2, true⟩,
  ⟨5, 6, false⟩,
  ⟨3, 6, false⟩,
  ⟨7, 6, false⟩,
  ⟨3, 8, false⟩,
  ⟨7, 4, false⟩,
  ⟨3, 2, false⟩
]

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 8, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 5, 10, 7⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 6, 8, 11⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 6, 12, 11⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 7, 10, 4⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 8, 12, 5⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 3, 6, 9⟩
]

private theorem t2 : check d1 d2 6 c2 = true := by decide +kernel

private theorem m2 : Models d2 6 2 :=
  matches_step m1 c2 t2

private def c3 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 0, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 0, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 0, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 0, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 0, 9, 5⟩,
  ⟨⟨some ⟨0, true, 1⟩, false⟩, 0, 10, 11⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 0, 12, 13⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 0, 14, 15⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 0, 16, 8⟩,
  ⟨⟨some ⟨0, true, 3⟩, false⟩, 0, 17, 18⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 0, 12, 19⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 0, 20, 7⟩,
  ⟨⟨some ⟨2, true, 4⟩, false⟩, 0, 21, 15⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 0, 16, 22⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 0, 21, 23⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 0, 10, 24⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 0, 25, 18⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 0, 26, 8⟩,
  ⟨⟨some ⟨2, true, 1⟩, false⟩, 0, 21, 2⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 0, 10, 18⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 0, 16, 27⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 0, 28, 13⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 0, 21, 5⟩,
  ⟨⟨some ⟨1, true, 8⟩, false⟩, 0, 12, 8⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 0, 25, 9⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 0, 10, 7⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 0, 28, 15⟩,
  ⟨⟨some ⟨1, true, 7⟩, false⟩, 0, 20, 22⟩
]

private theorem t3 : check d2 emptyDFA 6 c3 = true := by decide +kernel

private theorem m3 : Models emptyDFA 6 3 :=
  matches_step m2 c3 t3

theorem upper (w : Word) : avoids 6 3 w = false := none_of_matches m3 w

theorem lower : avoids 6 2 (bits (3/2)) = true := by decide +kernel

end R6

end Gap

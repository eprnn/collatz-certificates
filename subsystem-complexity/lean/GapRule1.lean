import GapCert

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Gap

namespace R1

private theorem m0 : Models allWords 1 0 := matches_zero _

private def d1 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 2, false⟩,
  ⟨1, 2, true⟩,
  ⟨3, 3, false⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 5, 2⟩,
  ⟨⟨none, false⟩, 3, 3, 3⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 2, 1, 2⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 1, 3, 2⟩
]

private theorem t1 : check allWords d1 1 c1 = true := by decide +kernel

private theorem m1 : Models d1 1 1 :=
  matches_step m0 c1 t1

private def d2 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨3, 2, true⟩,
  ⟨3, 3, false⟩
]

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨none, false⟩, 3, 3, 3⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 3, 3, 6⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 3, 7, 6⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 3, 3, 6⟩
]

private theorem t2 : check d1 d2 1 c2 = true := by decide +kernel

private theorem m2 : Models d2 1 2 :=
  matches_step m1 c2 t2

private def c3 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 0, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 0, 4, 5⟩,
  ⟨⟨none, false⟩, 0, 3, 3⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 0, 3, 6⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 0, 7, 5⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 0, 7, 6⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 0, 3, 6⟩
]

private theorem t3 : check d2 emptyDFA 1 c3 = true := by decide +kernel

private theorem m3 : Models emptyDFA 1 3 :=
  matches_step m2 c3 t3

theorem upper (w : Word) : avoids 1 3 w = false := none_of_matches m3 w

theorem lower : avoids 1 2 (bits (3/2)) = true := by decide +kernel

end R1

end Gap

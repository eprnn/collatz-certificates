import GapCert

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Gap

namespace R2

private theorem m0 : Models allWords 2 0 := matches_zero _

private def d1 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨1, 1, false⟩,
  ⟨1, 2, true⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨none, false⟩, 1, 1, 1⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 1, 2⟩
]

private theorem t1 : check allWords d1 2 c1 = true := by decide +kernel

private theorem m1 : Models d1 2 1 :=
  matches_step m0 c1 t1

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨none, false⟩, 0, 1, 1⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 0, 1, 3⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 0, 1, 3⟩
]

private theorem t2 : check d1 emptyDFA 2 c2 = true := by decide +kernel

private theorem m2 : Models emptyDFA 2 2 :=
  matches_step m1 c2 t2

theorem upper (w : Word) : avoids 2 2 w = false := none_of_matches m2 w

theorem lower : avoids 2 1 (bits (3/2)) = true := by decide +kernel

end R2

end Gap

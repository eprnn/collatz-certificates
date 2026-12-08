import GapCert

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Gap

namespace R0

private theorem m0 : Models allWords 0 0 := matches_zero _

private def d1 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 2, false⟩,
  ⟨1, 2, true⟩,
  ⟨4, 5, false⟩,
  ⟨4, 4, false⟩,
  ⟨3, 2, true⟩
]

private def c1 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 4⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 5, 2⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨2, false, 0⟩, true⟩, 2, 1, 2⟩,
  ⟨⟨some ⟨1, true, 0⟩, false⟩, 1, 3, 2⟩,
  ⟨⟨none, false⟩, 4, 6, 6⟩,
  ⟨⟨some ⟨1, true, 0⟩, true⟩, 5, 3, 2⟩
]

private theorem t1 : check allWords d1 0 c1 = true := by decide +kernel

private theorem m1 : Models d1 0 1 :=
  matches_step m0 c1 t1

private def d2 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 2, true⟩,
  ⟨5, 6, false⟩,
  ⟨3, 7, false⟩,
  ⟨5, 5, false⟩,
  ⟨3, 8, true⟩,
  ⟨5, 8, false⟩,
  ⟨9, 2, true⟩,
  ⟨3, 5, false⟩
]

private def c2 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 8, 9⟩,
  ⟨⟨some ⟨2, true, 2⟩, true⟩, 2, 4, 5⟩,
  ⟨⟨none, false⟩, 5, 6, 6⟩,
  ⟨⟨some ⟨1, true, 2⟩, true⟩, 6, 8, 10⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 7, 11, 12⟩,
  ⟨⟨some ⟨2, true, 1⟩, true⟩, 8, 13, 5⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 5, 14, 15⟩,
  ⟨⟨some ⟨2, true, 5⟩, true⟩, 8, 13, 5⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 9, 16, 15⟩,
  ⟨⟨some ⟨0, true, 4⟩, false⟩, 5, 6, 11⟩,
  ⟨⟨some ⟨2, true, 4⟩, false⟩, 5, 11, 15⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 3, 6, 7⟩
]

private theorem t2 : check d1 d2 0 c2 = true := by decide +kernel

private theorem m2 : Models d2 0 2 :=
  matches_step m1 c2 t2

private def d3 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, false⟩,
  ⟨6, 7, false⟩,
  ⟨3, 8, false⟩,
  ⟨9, 5, false⟩,
  ⟨6, 6, false⟩,
  ⟨3, 10, true⟩,
  ⟨6, 11, false⟩,
  ⟨12, 8, false⟩,
  ⟨13, 14, true⟩,
  ⟨13, 15, true⟩,
  ⟨6, 16, false⟩,
  ⟨12, 6, false⟩,
  ⟨6, 15, false⟩,
  ⟨17, 5, false⟩,
  ⟨3, 18, true⟩,
  ⟨6, 8, false⟩,
  ⟨13, 6, true⟩
]

private def c3 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 5, 9, 5⟩,
  ⟨⟨none, false⟩, 6, 6, 6⟩,
  ⟨⟨some ⟨1, true, 2⟩, true⟩, 7, 10, 11⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 8, 12, 13⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 9, 14, 8⟩,
  ⟨⟨some ⟨0, true, 2⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨2, true, 4⟩, true⟩, 10, 15, 16⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 6, 17, 18⟩,
  ⟨⟨some ⟨2, true, 6⟩, true⟩, 11, 15, 19⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 12, 6, 20⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 13, 21, 18⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 14, 12, 19⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 6, 6, 12⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 6, 12, 18⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 15, 22, 5⟩,
  ⟨⟨some ⟨1, true, 8⟩, true⟩, 16, 10, 23⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 12, 6, 20⟩,
  ⟨⟨some ⟨1, true, 9⟩, false⟩, 17, 17, 8⟩,
  ⟨⟨some ⟨2, true, 9⟩, true⟩, 18, 15, 18⟩
]

private theorem t3 : check d2 d3 0 c3 = true := by decide +kernel

private theorem m3 : Models d3 0 3 :=
  matches_step m2 c3 t3

private def d4 : DFA Nat := tab #[
  ⟨1, 2, false⟩,
  ⟨3, 0, false⟩,
  ⟨4, 5, false⟩,
  ⟨6, 7, false⟩,
  ⟨3, 8, false⟩,
  ⟨9, 10, false⟩,
  ⟨6, 6, false⟩,
  ⟨11, 12, false⟩,
  ⟨6, 13, false⟩,
  ⟨14, 8, false⟩,
  ⟨15, 10, false⟩,
  ⟨6, 16, false⟩,
  ⟨17, 18, true⟩,
  ⟨17, 19, true⟩,
  ⟨6, 20, false⟩,
  ⟨14, 21, false⟩,
  ⟨11, 22, false⟩,
  ⟨23, 6, false⟩,
  ⟨6, 24, false⟩,
  ⟨25, 26, false⟩,
  ⟨11, 27, false⟩,
  ⟨6, 28, false⟩,
  ⟨29, 18, true⟩,
  ⟨6, 30, false⟩,
  ⟨25, 31, false⟩,
  ⟨6, 21, false⟩,
  ⟨6, 31, false⟩,
  ⟨29, 6, true⟩,
  ⟨17, 32, true⟩,
  ⟨33, 6, false⟩,
  ⟨34, 27, false⟩,
  ⟨35, 10, false⟩,
  ⟨25, 6, false⟩,
  ⟨6, 36, false⟩,
  ⟨6, 37, false⟩,
  ⟨14, 6, false⟩,
  ⟨6, 27, false⟩,
  ⟨11, 38, false⟩,
  ⟨6, 18, false⟩
]

private def c4 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 1, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 2, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 3, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 4, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 5, 9, 10⟩,
  ⟨⟨none, false⟩, 6, 6, 6⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 7, 11, 12⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 8, 13, 14⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 9, 15, 8⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 10, 16, 10⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 11, 6, 17⟩,
  ⟨⟨some ⟨2, true, 4⟩, true⟩, 12, 18, 19⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 6, 20, 21⟩,
  ⟨⟨some ⟨2, true, 7⟩, true⟩, 13, 18, 22⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 14, 6, 23⟩,
  ⟨⟨some ⟨1, true, 9⟩, false⟩, 15, 15, 24⟩,
  ⟨⟨some ⟨1, true, 5⟩, false⟩, 16, 11, 25⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 17, 26, 21⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 18, 13, 27⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 6, 6, 13⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 6, 13, 21⟩,
  ⟨⟨some ⟨2, true, 10⟩, false⟩, 19, 28, 29⟩,
  ⟨⟨some ⟨1, true, 11⟩, false⟩, 20, 30, 31⟩,
  ⟨⟨some ⟨2, true, 12⟩, false⟩, 21, 13, 32⟩,
  ⟨⟨some ⟨2, true, 9⟩, true⟩, 22, 33, 19⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 23, 6, 34⟩,
  ⟨⟨some ⟨2, true, 11⟩, false⟩, 24, 28, 35⟩,
  ⟨⟨some ⟨1, true, 13⟩, false⟩, 25, 20, 24⟩,
  ⟨⟨some ⟨2, true, 14⟩, false⟩, 26, 13, 35⟩,
  ⟨⟨some ⟨0, true, 15⟩, false⟩, 11, 6, 17⟩,
  ⟨⟨some ⟨2, true, 13⟩, true⟩, 27, 33, 21⟩,
  ⟨⟨some ⟨2, true, 16⟩, true⟩, 28, 18, 36⟩,
  ⟨⟨some ⟨1, true, 12⟩, false⟩, 29, 37, 21⟩,
  ⟨⟨some ⟨1, true, 10⟩, false⟩, 30, 38, 31⟩,
  ⟨⟨some ⟨2, true, 15⟩, false⟩, 31, 39, 10⟩,
  ⟨⟨some ⟨2, true, 18⟩, false⟩, 32, 28, 21⟩,
  ⟨⟨some ⟨0, true, 16⟩, false⟩, 33, 6, 40⟩,
  ⟨⟨some ⟨0, true, 14⟩, false⟩, 34, 6, 41⟩,
  ⟨⟨some ⟨1, true, 17⟩, false⟩, 35, 15, 21⟩,
  ⟨⟨some ⟨1, true, 18⟩, false⟩, 36, 20, 31⟩,
  ⟨⟨some ⟨1, true, 15⟩, false⟩, 37, 11, 42⟩,
  ⟨⟨some ⟨2, true, 17⟩, false⟩, 38, 13, 19⟩
]

private theorem t4 : check d3 d4 0 c4 = true := by decide +kernel

private theorem m4 : Models d4 0 4 :=
  matches_step m3 c4 t4

private def c5 : Array Row := #[
  ⟨⟨some ⟨2, false, 0⟩, false⟩, 0, 1, 2⟩,
  ⟨⟨some ⟨1, false, 0⟩, false⟩, 0, 3, 0⟩,
  ⟨⟨some ⟨2, true, 0⟩, false⟩, 0, 4, 5⟩,
  ⟨⟨some ⟨0, true, 0⟩, false⟩, 0, 6, 7⟩,
  ⟨⟨some ⟨1, true, 1⟩, false⟩, 0, 3, 8⟩,
  ⟨⟨some ⟨2, true, 2⟩, false⟩, 0, 9, 10⟩,
  ⟨⟨none, false⟩, 0, 6, 6⟩,
  ⟨⟨some ⟨1, true, 2⟩, false⟩, 0, 11, 12⟩,
  ⟨⟨some ⟨2, true, 3⟩, false⟩, 0, 13, 14⟩,
  ⟨⟨some ⟨1, true, 4⟩, false⟩, 0, 15, 8⟩,
  ⟨⟨some ⟨2, true, 5⟩, false⟩, 0, 16, 17⟩,
  ⟨⟨some ⟨0, true, 5⟩, false⟩, 0, 6, 18⟩,
  ⟨⟨some ⟨2, true, 4⟩, false⟩, 0, 19, 20⟩,
  ⟨⟨some ⟨1, true, 6⟩, false⟩, 0, 21, 22⟩,
  ⟨⟨some ⟨2, true, 7⟩, false⟩, 0, 23, 24⟩,
  ⟨⟨some ⟨0, true, 8⟩, false⟩, 0, 6, 25⟩,
  ⟨⟨some ⟨1, true, 9⟩, false⟩, 0, 15, 26⟩,
  ⟨⟨some ⟨2, true, 10⟩, false⟩, 0, 27, 17⟩,
  ⟨⟨some ⟨1, true, 10⟩, false⟩, 0, 28, 29⟩,
  ⟨⟨some ⟨1, true, 3⟩, false⟩, 0, 30, 22⟩,
  ⟨⟨some ⟨2, true, 8⟩, false⟩, 0, 13, 31⟩,
  ⟨⟨some ⟨0, true, 6⟩, false⟩, 0, 6, 13⟩,
  ⟨⟨some ⟨2, true, 6⟩, false⟩, 0, 13, 22⟩,
  ⟨⟨some ⟨1, true, 11⟩, false⟩, 0, 32, 22⟩,
  ⟨⟨some ⟨2, true, 12⟩, false⟩, 0, 33, 34⟩,
  ⟨⟨some ⟨1, true, 13⟩, false⟩, 0, 35, 36⟩,
  ⟨⟨some ⟨2, true, 14⟩, false⟩, 0, 13, 37⟩,
  ⟨⟨some ⟨1, true, 15⟩, false⟩, 0, 38, 26⟩,
  ⟨⟨some ⟨0, true, 10⟩, false⟩, 0, 6, 18⟩,
  ⟨⟨some ⟨2, true, 15⟩, false⟩, 0, 39, 40⟩,
  ⟨⟨some ⟨0, true, 7⟩, false⟩, 0, 6, 41⟩,
  ⟨⟨some ⟨2, true, 13⟩, false⟩, 0, 33, 42⟩,
  ⟨⟨some ⟨0, true, 16⟩, false⟩, 0, 6, 43⟩,
  ⟨⟨some ⟨1, true, 17⟩, false⟩, 0, 21, 44⟩,
  ⟨⟨some ⟨2, true, 18⟩, false⟩, 0, 13, 45⟩,
  ⟨⟨some ⟨0, true, 19⟩, false⟩, 0, 6, 46⟩,
  ⟨⟨some ⟨2, true, 17⟩, false⟩, 0, 47, 22⟩,
  ⟨⟨some ⟨2, true, 20⟩, false⟩, 0, 23, 48⟩,
  ⟨⟨some ⟨0, true, 21⟩, false⟩, 0, 6, 49⟩,
  ⟨⟨some ⟨1, true, 14⟩, false⟩, 0, 50, 22⟩,
  ⟨⟨some ⟨2, true, 21⟩, false⟩, 0, 13, 51⟩,
  ⟨⟨some ⟨1, true, 12⟩, false⟩, 0, 52, 36⟩,
  ⟨⟨some ⟨2, true, 19⟩, false⟩, 0, 53, 54⟩,
  ⟨⟨some ⟨1, true, 22⟩, false⟩, 0, 52, 55⟩,
  ⟨⟨some ⟨2, true, 23⟩, false⟩, 0, 13, 56⟩,
  ⟨⟨some ⟨2, true, 24⟩, false⟩, 0, 53, 57⟩,
  ⟨⟨some ⟨1, true, 26⟩, false⟩, 0, 58, 22⟩,
  ⟨⟨some ⟨1, true, 23⟩, false⟩, 0, 59, 22⟩,
  ⟨⟨some ⟨2, true, 27⟩, false⟩, 0, 60, 22⟩,
  ⟨⟨some ⟨1, true, 28⟩, false⟩, 0, 61, 36⟩,
  ⟨⟨some ⟨0, true, 20⟩, false⟩, 0, 6, 62⟩,
  ⟨⟨some ⟨2, true, 28⟩, false⟩, 0, 33, 63⟩,
  ⟨⟨some ⟨0, true, 18⟩, false⟩, 0, 6, 64⟩,
  ⟨⟨some ⟨1, true, 25⟩, false⟩, 0, 38, 22⟩,
  ⟨⟨some ⟨2, true, 26⟩, false⟩, 0, 13, 57⟩,
  ⟨⟨some ⟨2, true, 29⟩, false⟩, 0, 65, 22⟩,
  ⟨⟨some ⟨2, true, 30⟩, false⟩, 0, 66, 48⟩,
  ⟨⟨some ⟨2, true, 31⟩, false⟩, 0, 67, 17⟩,
  ⟨⟨some ⟨0, true, 31⟩, false⟩, 0, 6, 18⟩,
  ⟨⟨some ⟨0, true, 30⟩, false⟩, 0, 6, 62⟩,
  ⟨⟨some ⟨1, true, 29⟩, false⟩, 0, 21, 68⟩,
  ⟨⟨some ⟨0, true, 32⟩, false⟩, 0, 6, 13⟩,
  ⟨⟨some ⟨1, true, 27⟩, false⟩, 0, 21, 55⟩,
  ⟨⟨some ⟨2, true, 32⟩, false⟩, 0, 53, 22⟩,
  ⟨⟨some ⟨1, true, 24⟩, false⟩, 0, 58, 69⟩,
  ⟨⟨some ⟨1, true, 33⟩, false⟩, 0, 70, 22⟩,
  ⟨⟨some ⟨1, true, 34⟩, false⟩, 0, 71, 22⟩,
  ⟨⟨some ⟨1, true, 35⟩, false⟩, 0, 21, 26⟩,
  ⟨⟨some ⟨2, true, 33⟩, false⟩, 0, 13, 72⟩,
  ⟨⟨some ⟨2, true, 25⟩, false⟩, 0, 13, 40⟩,
  ⟨⟨some ⟨0, true, 36⟩, false⟩, 0, 6, 62⟩,
  ⟨⟨some ⟨0, true, 37⟩, false⟩, 0, 6, 73⟩,
  ⟨⟨some ⟨2, true, 36⟩, false⟩, 0, 13, 48⟩,
  ⟨⟨some ⟨1, true, 38⟩, false⟩, 0, 52, 22⟩
]

private theorem t5 : check d4 emptyDFA 0 c5 = true := by decide +kernel

private theorem m5 : Models emptyDFA 0 5 :=
  matches_step m4 c5 t5

theorem upper (w : Word) : avoids 0 5 w = false := none_of_matches m5 w

theorem lower : avoids 0 4 (bits (25/2)) = true := by decide +kernel

end R0

end Gap

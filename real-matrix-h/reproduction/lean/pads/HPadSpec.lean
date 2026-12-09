import HPadNumbers
import HPadWords

/-! Common interface for the three formalized parts of Lemma H-1.1.
All spellings are most significant digit first and retain leading zeros. -/
namespace CollatzH.Pad

noncomputable def S (q j : ℕ) := tritsOf (j * ternWidth q) (cVal q j)
noncomputable def P (q : ℕ) := tritsOf (ternWidth q) (pVal q)
noncomputable def B (q : ℕ) := bitsOf (binWidth q) (bVal q)
def cycleHistory (q : ℕ) : List Branch := .a :: List.replicate q .b

def ArithmeticClaim (q N : ℕ) : Prop :=
  (denom q).Coprime 6 ∧ num q - denom q = 9^q ∧
  (k0 q).Coprime (denom q) ∧ 2^N - 1 < denom q ∧
  2 ≤ period q ∧ denom q * 2^N < 3^(ternWidth q) ∧
  denom q * 2^N < 2^(binWidth q) ∧
  period q = orderOf ((2^(beta q) : ℕ) : ZMod (denom q))

/-- The two last equalities specify the first digits of the rational k0/D
by integer division, i.e. by floor after multiplication by the radix power. -/
def SpellingClaim (q j : ℕ) : Prop :=
  0 < k0 q ∧ k0 q < denom q ∧
  0 < cVal q j ∧ cVal q j < 3^(j * ternWidth q) ∧
  denom q * cVal q j + num q = k0 q * 3^(j * ternWidth q) ∧
  (S q j).length = j * ternWidth q ∧ offsetTrits (S q j) = cVal q j ∧
  S q (j+1) = P q ++ S q j ∧
  P q = tritsOf (ternWidth q) ((3^(ternWidth q) * k0 q) / denom q) ∧
  B q = bitsOf (binWidth q) ((2^(binWidth q) * k0 q) / denom q)

/-- A suffix-only certificate and its lift through any fixed prefix.
The three counts are carries, right-end ff firings, and right-end ttt firings. -/
def RewritingClaim (q j k : ℕ) : Prop :=
  let src := bitsWord (repeatWord k (B q)) ++ tritsWord (S q j) ++ [Letter.R]
  let dst := tritsWord (S q (j+k)) ++ [Letter.R]
  ∃ c : ℕ, Counted src c (k*period q) (k*q*period q) dst ∧
    ∀ pre : Word, Counted (pre ++ src) c (k*period q) (k*q*period q) (pre ++ dst)

end CollatzH.Pad

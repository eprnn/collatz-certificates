module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! Arithmetic data for the periodic binary and ternary pads of system H. -/
@[expose] public section
namespace CollatzH.Pad

def tau (q : ℕ) := 2*q+1
def beta (q : ℕ) := 3*q+2
def denom (q : ℕ) := 3^(tau q)-2^(beta q)
def num (q : ℕ) := 4*(9^q-8^q)
def k0 (q : ℕ) := num q % denom q
noncomputable def period (q : ℕ) := orderOf ((3^(tau q) : ℕ) : ZMod (denom q))
noncomputable def ternWidth (q : ℕ) := period q * tau q
noncomputable def binWidth (q : ℕ) := period q * beta q
noncomputable def cVal (q j : ℕ) := (k0 q * 3^(j * ternWidth q) - num q) / denom q
noncomputable def pVal (q : ℕ) := k0 q * (3^(ternWidth q) - 1) / denom q
noncomputable def bVal (q : ℕ) := k0 q * (2^(binWidth q) - 1) / denom q

end CollatzH.Pad

import LabelledDiamond
import PowerCliqueCoverage

namespace ClockedYAH
open PowerCliqueWQO PowerCliqueCoverage

/-- The budget belongs to each individual right marker. Ternary digits keep
one birth label throughout their crossing of the binary digits. -/
inductive Tok where
  | bit (b : Bool)
  | tern (tag : Nat) (c : Carry)
  | left
  | right (fuel : Nat)

abbrev TWord := List Tok

structure Label where
  rule : Rule
  tag : Nat
 deriving DecidableEq

def Tok.erase : Tok → Sym
  | .bit b => PowerCliqueWQO.bit b
  | .tern _ c => c.sym
  | .left => .L
  | .right _ => .R

def erase (w : TWord) := w.map Tok.erase

def closed (bs : Bits) (k : Nat) : TWord := .left :: bs.map Tok.bit ++ [.right k]

def rightRule (b : Bool) : Rule := ([PowerCliqueWQO.bit b, .R],rightOutput b)

inductive RuleAt : Tok → Tok → Label → TWord → Prop where
  | middle (b : Bool) (j : Nat) (c : Carry) :
      RuleAt (.bit b) (.tern j c) ⟨internalRule b c,j⟩
        [.tern j (push b c).1, .bit (push b c).2]
  | boundary (j : Nat) (c : Carry) :
      RuleAt .left (.tern j c) ⟨boundaryRule c,j⟩ (.left :: c.head.map Tok.bit)
  | even (k : Nat) : RuleAt (.bit false) (.right (k+1)) ⟨rightRule false,k+1⟩ [.right k]
  | odd (k : Nat) : RuleAt (.bit true) (.right (k+1)) ⟨rightRule true,k+1⟩ [.tern (k+1) .two,.right k]

inductive Step : TWord → Label → TWord → Prop where
  | here {a b l out} {s : TWord} : RuleAt a b l out → Step (a::b::s) l (out++s)
  | there {s l t} (a : Tok) : Step s l t → Step (a::s) l (a::t)

abbrev Path := LabelledDiamond.Path Step

theorem Step.prefix {s l t} (h : Step s l t) (p : TWord) : Step (p++s) l (p++t) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact Step.there a ih

theorem Step.suffix {s l t} (h : Step s l t) (q : TWord) : Step (s++q) l (t++q) := by
  induction h with
  | @here a b l out s rule => simpa [List.append_assoc] using (Step.here (s := s++q) rule)
  | there a h ih => exact Step.there a ih

private theorem at_unique {a b l out r v} (h : RuleAt a b l out) (h' : RuleAt a b r v) :
    l = r ∧ out = v := by cases h <;> cases h' <;> exact ⟨rfl,rfl⟩

private theorem no_overlap {a b c l r out v} (h : RuleAt a b l out) (h' : RuleAt b c r v) : False := by
  cases h <;> cases h'

private theorem skip_neighbour {a b l out r s v} (h : RuleAt a b l out) (other : Step (b::s) r v) :
    ∃ t, Step s r t ∧ v = b::t := by
  cases other with
  | here h' => exact (no_overlap h h').elim
  | there _ h' => exact ⟨_,h',rfl⟩

/-- Equal positions give the same rule and target; distinct positions are disjoint.
This holds for arbitrary finite words, including words with several right markers. -/
theorem diamond : LabelledDiamond.Diamond Step := by
  intro x l y r z h g
  induction h generalizing r z with
  | @here a b l out s atRule =>
    cases g with
    | here gr =>
      obtain ⟨rfl,rfl⟩ := at_unique atRule gr
      exact .inl ⟨rfl,rfl⟩
    | there _ gr =>
      obtain ⟨v,hv,rfl⟩ := skip_neighbour atRule gr
      exact .inr ⟨out++v, hv.prefix out, Step.here atRule⟩
  | @there s l t a old ih =>
    cases g with
    | here gr =>
      obtain ⟨v,hv,rfl⟩ := skip_neighbour gr old
      exact .inr ⟨_, Step.here gr, hv.prefix _⟩
    | there _ gr =>
      rcases ih gr with ⟨rfl,rfl⟩ | ⟨v,hv,hv'⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨a::v, .there a hv, .there a hv'⟩

end ClockedYAH

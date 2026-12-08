import PowerCliqueWQO

namespace PowerCliqueAmplify
open PowerCliqueWQO

universe u

/-- After dropping the leading 1, each extra power of two appends one zero bit. -/
theorem encode_power_succ (n : Nat) :
    encode (2 ^ (n + 1)) = encode (2 ^ n) ++ [false] := by
  have large := Nat.two_pow_pos n
  conv => lhs; rw [encode]
  rw [Nat.pow_succ]
  have yes : 2 ≤ 2 ^ n * 2 := by omega
  simp [yes]

def prefixAt {α : Type u} (I : Sym → α → α) (p : α) (n : Nat) :=
  eval I (binaryPrefix (encode (2 ^ n))) p

theorem prefix_succ {α : Type u} (I : Sym → α → α) (p : α) (n : Nat) :
    prefixAt I p (n+1) = I .f (prefixAt I p n) := by
  simp [prefixAt, encode_power_succ, binaryPrefix, List.map_append, eval, eval_append, bit]

/-- Every weakly monotone interpretation has a prefix comparable to all the
prefixes at the positive multiples of one gap beyond it. -/
theorem prefix_multiples {α : Type u} (W : WQO α) (I : Sym → α → α)
    (mono : WeakMono W I) (p : α) (start : Nat) :
    ∃ i d : Nat, start ≤ i ∧ 0 < d ∧
      ∀ h : Nat, W.le (prefixAt I p i) (prefixAt I p (i + h*d)) := by
  obtain ⟨s,t,st,hst⟩ := W.goodPair (fun n => prefixAt I p (start+n))
  let i := start+s
  let d := t-s
  have base : W.le (prefixAt I p i) (prefixAt I p (i+d)) := by
    have eq : i+d = start+t := by dsimp [i,d]; omega
    simpa [i, eq] using hst
  have shift : ∀ k, W.le (prefixAt I p (i+k)) (prefixAt I p (i+d+k)) := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      simpa only [Nat.add_succ, prefix_succ] using mono .f ih
  refine ⟨i,d,by simp [i],by dsimp [d]; omega,?_⟩
  intro h
  induction h with
  | zero => simpa using W.refl (prefixAt I p i)
  | succ h ih =>
    apply W.trans ih
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using shift (h*d)

theorem no_marked_multiples {α : Type u} [Nonempty α]
    (W : WQO α) (I : Sym → α → α) (lt : α → α → Prop)
    (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : WeakMono W I) (strictMono : StrictMono lt I) (weak : WeakRules W I)
    (rule : Word × Word) (strict : ∀ p, lt (eval I rule.2 p) (eval I rule.1 p))
    (hits : ∀ i d : Nat, 10 ≤ i → 0 < d → ∃ h a B : Nat,
      0 < h ∧ B < 2 ^ a ∧ MarkedStep rule (closed (encode (2 ^ a * 2 ^ i + B)))
          (closed (encode (2 ^ a * 2 ^ (i + h*d) + B)))) : False := by
  obtain ⟨p⟩ := ‹Nonempty α›
  obtain ⟨i,d,hi,hd,good⟩ := prefix_multiples W I mono p 10
  obtain ⟨h,a,B,_,bound,mark⟩ := hits i d hi hd
  obtain ⟨_,left,right,before,after⟩ := mark
  have comparison := eval_mono mono ((suffixBits a B).map bit ++ [Sym.R]) (good h)
  have extend : ∀ n : Nat, eval I (closed (encode (2 ^ a * 2 ^ n + B))) p =
      eval I ((suffixBits a B).map bit ++ [Sym.R]) (prefixAt I p n) := by
    intro n
    rw [encode_append_suffix _ _ _ (Nat.two_pow_pos n) bound, closed_append, eval_append]
    rfl
  rw [← extend _, ← extend _] at comparison
  have reverse := W.trans (path_weak mono weak before p)
                    (W.trans comparison (path_weak mono weak after p))
  apply compatible (eval_strict_mono strictMono right (strict (eval I left p)))
  simpa only [eval_append] using reverse

end PowerCliqueAmplify

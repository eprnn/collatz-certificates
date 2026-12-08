import PowerCliqueSlopes
import PowerCliqueBarrier

/- The original eleven rules, interpreted from right to left. -/
namespace RLPumpBridge

open PowerCliqueWQO
universe u

def evalRL {X : Type u} (I : Sym → X → X) : Word → X → X
  | [], x => x
  | b::w, x => I b (evalRL I w x)

theorem evalRL_append {X : Type u} (I : Sym → X → X) (w v : Word) (x : X) :
    evalRL I (w++v) x = evalRL I w (evalRL I v x) := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [List.cons_append, evalRL, ih]

def iter {X : Type u} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem iter_add {X : Type u} (f : X → X) (a b : Nat) (z : X) :
    iter f (a+b) z = iter f b (iter f a z) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

def Preserves {X : Type u} (le : X → X → Prop) (I : Sym → X → X) : Prop :=
  ∀ s a b, le a b → le (I s a) (I s b)

def WeakRulesRL {X : Type u} (le : X → X → Prop) (I : Sym → X → X) : Prop :=
  ∀ r ∈ rules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)

theorem eval_preserves {X : Type u} {rel : X → X → Prop} {I : Sym → X → X}
    (mono : Preserves rel I) (w : Word) {a b : X} (ab : rel a b) :
    rel (evalRL I w a) (evalRL I w b) := by
  induction w with
  | nil => exact ab
  | cons s w ih => exact mono s _ _ ih

theorem path_weak {X : Type u} {le : X → X → Prop} {I : Sym → X → X}
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : Preserves le I) (weak : WeakRulesRL le I) {u v : Word} (path : Path u v) (p : X) :
    le (evalRL I v p) (evalRL I u p) := by
  induction path with
  | refl => exact refl _
  | tail _ step ih =>
    apply trans _ ih
    cases step with
    | context left right hr =>
      simpa only [evalRL_append] using eval_preserves mono left (weak _ hr (evalRL I right p))

theorem eval_power {X : Type u} (I : Sym → X → X) (i : Nat) (q : X) :
    evalRL I ((encode (2^i)).map bit) q = iter (I .f) i q := by
  induction i generalizing q with
  | zero => simp [encode, evalRL, iter]
  | succ i ih =>
    rw [PowerCliqueAmplify.encode_power_succ, List.map_append, evalRL_append, ih]
    change iter (I .f) i (I .f q) = iter (I .f) (i+1) q
    have eq := iter_add (I .f) 1 i q
    rw [Nat.add_comm 1 i] at eq
    exact eq.symm

theorem close_power {X : Type u} (I : Sym → X → X) (i a B : Nat)
    (bound : B < 2 ^ a) (p : X) :
    evalRL I (closed (encode (2^a*2^i+B))) p =
      I .L (iter (I .f) i (evalRL I ((suffixBits a B).map bit ++ [.R]) p)) := by
  rw [encode_append_suffix _ _ _ (Nat.two_pow_pos _) bound, closed_append, evalRL_append]
  simp only [binaryPrefix, evalRL, eval_power]

/-- A fixed comparison of f-iterates on all suffix states suffices. -/
theorem no_uniform_rule {X : Type u} [Nonempty X] (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : Preserves lt I) (weak : WeakRulesRL le I)
    (K T : Nat) (hT : 0 < T)
    (pump : ∀ x, le (iter (I .f) K x) (iter (I .f) (K+T) x)) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (evalRL I rule.2 p) (evalRL I rule.1 p) := by
  intro rule hr strict
  obtain ⟨p⟩ := ‹Nonempty X›
  let i := K+10
  have shift : ∀ n x, le (iter (I .f) (K+n) x) (iter (I .f) (K+n+T) x) := by
    intro n x
    induction n with
    | zero => simpa using pump x
    | succ n ih =>
      have e : K+(n+1)+T = (K+n+T)+1 := by omega
      rw [e]
      exact mono .f _ _ ih
  have multiples : ∀ h x, le (iter (I .f) i x) (iter (I .f) (i+h*T) x) := by
    intro h x
    induction h with
    | zero => simpa using refl (iter (I .f) i x)
    | succ h ih =>
      apply trans ih
      have step := shift (10+h*T) x
      simpa only [i, Nat.succ_mul, Nat.add_assoc] using step
  obtain ⟨h,a,B,_,bound,marked⟩ :=
    PowerCliqueBarrier.all_rule_hits PowerCliqueSlopes.slopeGaps i T (by dsimp [i]; omega) hT
  obtain ⟨_,left,right,before,after⟩ := marked rule hr
  let q := evalRL I ((suffixBits a B).map bit ++ [.R]) p
  have comparison := mono .L _ _ (multiples h q)
  have compareWords : le (evalRL I (closed (encode (2^a*2^i+B))) p)
      (evalRL I (closed (encode (2^a*2^(i+h*T)+B))) p) := by
    simpa only [close_power I _ _ _ bound p] using comparison
  have reverse := trans (path_weak refl trans mono weak before p)
                    (trans compareWords (path_weak refl trans mono weak after p))
  apply compatible (eval_preserves strictMono left (strict (evalRL I right p)))
  simpa only [evalRL_append] using reverse

end RLPumpBridge

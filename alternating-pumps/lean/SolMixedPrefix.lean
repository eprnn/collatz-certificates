import SolTPumpBridge

namespace SolMixedPrefix
open PowerCliqueWQO RLPumpBridge
universe u

def pair : Bool → Bits
  | false => [false, true]
  | true => [true, false]

def lead : Bool → Bits
  | false => []
  | true => [false]

def carry : Bool → Carry
  | false => .zero
  | true => .one

def offset : Bool → Nat
  | false => 1
  | true => 2

def repeats (b : Bool) : Nat → Bits
  | 0 => []
  | n+1 => pair b ++ repeats b n

def head (b : Bool) (n : Nat) : Bits := lead b ++ repeats b n

private theorem repeats_snoc (b : Bool) (n : Nat) :
    repeats b (n+1) = repeats b n ++ pair b := by
  induction n with
  | zero => simp [repeats]
  | succ n ih =>
    change pair b ++ repeats b (n+1) = (pair b ++ repeats b n) ++ pair b
    rw [ih, List.append_assoc]

theorem head_value (b : Bool) (n : Nat) :
    3 * value (head b n) + (carry b).val + 1 = 2 ^ (2*n+offset b+1) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    have hhead : head b (n+1) = head b n ++ pair b := by
      simp only [head, repeats_snoc, List.append_assoc]
    have he : 2 * (n+1) + offset b + 1 = (2*n + offset b + 1) + 2 := by omega
    rw [hhead, he, Nat.pow_add, ← ih]
    simp only [value, valueFrom_append]
    cases b
    · change 3 * (2 * (2 * value (head false n) + 0) + 1) + 0 + 1 =
        (3 * value (head false n) + 0 + 1) * 4
      omega
    · change 3 * (2 * (2 * value (head true n) + 1) + 0) + 1 + 1 =
        (3 * value (head true n) + 1 + 1) * 4
      omega

theorem encode_head (b : Bool) (n : Nat) :
    encode (value (head b n)) = head b n := encode_value _

def blockMap {X : Type u} (I : Sym → X → X) (b : Bool) (x : X) : X :=
  evalRL I ((pair b).map bit) x

theorem eval_repeats {X : Type u} (I : Sym → X → X) (b : Bool) (n : Nat) (p : X) :
    evalRL I ((repeats b n).map bit) p = iter (blockMap I b) n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeats, List.map_append, evalRL_append, ih, iter, blockMap]

def word (b : Bool) (n : Nat) (low : Bits) : Word :=
  binaryPrefix (head b n) ++ [(carry b).sym] ++ low.map bit ++ [.R]

theorem word_eval {X : Type u} (I : Sym → X → X) (b : Bool) (n : Nat)
    (low : Bits) (p : X) :
    evalRL I (word b n low) p =
      I .L (evalRL I ((lead b).map bit)
        (iter (blockMap I b) n (evalRL I ((carry b).sym :: (low.map bit ++ [.R])) p))) := by
  simp only [word, binaryPrefix, head, List.map_append, List.append_assoc,
    List.cons_append, List.nil_append, evalRL, evalRL_append, eval_repeats]

end SolMixedPrefix

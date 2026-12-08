import ClosedFRWords
import FRAbsorb

namespace FRGlobal
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open ClosedFRSimulation

/-- The expected arbitrary-word envelope, including the three shorter lengths. -/
def B : Nat → Nat
  | 0 | 1 => 0
  | 2 => 1
  | n+3 => H (n+1)

def winnerN (n : Nat) : Word := input (ClosedFR.starWord (n-2))

theorem b_large {n : Nat} (h : 3≤n) : B n=H (n-2) := by
  obtain ⟨t,eq⟩ : ∃ t, n=t+3 := ⟨n-3,by omega⟩
  subst n; rfl

private def atHead (a : Sym) : Word → List Word
  | [] => []
  | b::tail =>
    match DeletedDiamond.lookup a b with
    | none => []
    | some out => if ([a,b],out)=ban then [] else [out++tail]

private def successors : Word → List Word
  | [] => []
  | a::u => atHead a u ++ (successors u).map (a::·)

private theorem next_mem {w r z} (p : DeletedDiamond.Step allowed w r z) : z ∈ successors w := by
  induction p with
  | here look ok => exact List.mem_append_left _ (by simp [atHead,look,show _≠ban from ok])
  | there a _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

private def safe : Nat → Word → Bool
  | 0,w => (successors w).isEmpty
  | k+1,w => (successors w).all (safe k)

private theorem safe_sound (k : Nat) {w rs z} (good : safe k w=true)
    (p : ClosedFRSimulation.Path w rs z) : rs.length≤k := by
  induction k generalizing w rs z with
  | zero =>
    cases p with
    | nil => decide
    | cons h _ =>
      have mem := next_mem h
      rw [show successors _=[] from List.isEmpty_iff.mp good] at mem
      contradiction
  | succ k ih =>
    cases p with
    | nil => simp
    | cons h t =>
      have len := ih (List.all_eq_true.mp good _ (next_mem h)) t
      simpa using len

private def alphabet : List Sym := [L,f,t,d0,d1,d2,R]
private def words : Nat → List Word
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun x => (words k).map (x::·))

private theorem words_mem (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    exact List.mem_flatMap.mpr ⟨a,by cases a <;> decide,List.mem_map.mpr ⟨w,ih,rfl⟩⟩

private def cutoff (w : Word) :=
  if w.length=3 ∧ w≠[L,d0,R] then 5 else B w.length

private theorem certificate : ∀ k : Fin 4,
    (words k).all (fun w => safe (cutoff w) w) = true := by decide +kernel

theorem tiny {w rs z} (n : w.length≤3) (p : ClosedFRSimulation.Path w rs z) :
    rs.length ≤ B w.length ∧ (3≤w.length → rs.length=B w.length → w=winnerN w.length) := by
  have cert := certificate ⟨w.length,by omega⟩
  have len := safe_sound _ (List.all_eq_true.mp cert w (words_mem w)) p
  by_cases h : w.length=3 ∧ w≠[L,d0,R]
  · have cut : cutoff w=5 := by simp [cutoff,h]
    have target : B w.length=6 := by rw [h.1]; decide +kernel
    rw [cut] at len; rw [target]; exact ⟨by omega,by omega⟩
  · have cut : cutoff w=B w.length := by simp [cutoff,h]
    refine ⟨cut ▸ len,?_⟩
    intro wlen _
    have eq : w.length=3 := by omega
    have same : w=[L,d0,R] := by
      by_cases good : w=[L,d0,R]
      · exact good
      · exact (h ⟨eq,good⟩).elim
    rw [eq,same]; decide +kernel

end FRGlobal

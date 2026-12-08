from generate import delayed, jsonDF, names, arr, here
ms=[delayed(jsonDF[n]) for n in names]
states=[(0,)*9];ids={states[0]:0};ed=[]
for s in states:
 t=[]
 for b in (0,1):
  u=tuple(D[v][b] for D,v in zip(ms,s))
  if u not in ids:ids[u]=len(states);states.append(u)
  t.append(ids[u])
 ed.append(t)
vs=[[int(any(D[v][2] for D,v in zip(ms,states[b]))) for a,b in ed]]
for i in range(10):vs.append([vs[-1][a]+vs[-1][b] for a,b in ed])
f=here/'BasinSeed.lean'
f.write_text('''import BasinMachines

namespace GapBasin

def acceptEnd (s : Joint) : Bool := bit (jointEdge s true) 3 || bit (jointEdge s true) 6

def tally (s : Joint) : Nat → Nat
  | 0 => (acceptEnd s).toNat
  | k+1 => tally (jointEdge s false) k + tally (jointEdge s true) k

def seed (k : Nat) (s : Joint) : Nat := (('''+arr(arr(map(str,v)) for v in vs)+''')[k]!)[s]!

private theorem seed_zero : ∀ s : Joint, (acceptEnd s).toNat = seed 0 s := by decide +kernel
private theorem seed_step : ∀ (k : Fin 10) (s : Joint),
    seed (k.val+1) s = seed k.val (jointEdge s false) + seed k.val (jointEdge s true) := by decide +kernel

theorem tally_seed (n : Nat) (hn : n ≤ 10) (s : Joint) : tally s n = seed n s := by
  induction n generalizing s with
  | zero => exact seed_zero s
  | succ n ih =>
    rw [tally,ih (by omega),ih (by omega)]
    exact (seed_step ⟨n,by omega⟩ s).symm

end GapBasin
''')

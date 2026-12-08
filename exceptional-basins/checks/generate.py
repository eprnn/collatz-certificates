"""Generate kernel-checked reachable bisimulations against the independent basin DFAs."""
from pathlib import Path
import json
import runpy

here=Path(__file__).resolve().parent
gen=runpy.run_path(str(here/'preimage.py'))
origin=here/'automata.json'
jsonDF=json.loads(origin.read_bytes())
names=['f0','f1','f2','t0','t1','t2','L0','L1','L2']
arr=gen['arr']
boolean=gen['boolean']

def delayed(d):
    tr=d['transition'];yes=set(d['accept']);states=[(0,True)];ids={states[0]:0};nodes=[]
    for q,last in states:
        row=[]
        for b in (0,1):
            t=(tr[q][b],bool(b) and q in yes)
            if t not in ids:ids[t]=len(states);states.append(t)
            row.append(ids[t])
        nodes.append((*row,last))
    return nodes

def lean_dfa(nodes):
    return 'tab '+arr(f'⟨{a}, {b}, {boolean(f)}⟩' for a,b,f in nodes)

def fixedpoint(r,D):
    _,raw=gen['preimage'](D,r)
    states=[(0,0)];ids={states[0]:0};rows=[]
    for p,q in states:
        pre,_,edges=raw[p]
        assert pre[1]==(q!=0 and D[q-1][2])
        row=[]
        for b in (0,1):
            t=(edges[b],D[0 if q==0 else q-1][b]+1)
            if t not in ids:ids[t]=len(states);states.append(t)
            row.append(ids[t])
        rows.append((pre,q,row))
    return arr(gen['row'](x) for x in rows)

def main():
    out=['import BasinCore','','set_option maxRecDepth 65536','set_option maxHeartbeats 0','',
         'namespace GapBasin','open Gap','']
    machines=[]
    for r,name in enumerate(names):
        D=delayed(jsonDF[name]);machines.append(D)
        out+=[f'def d{r} : DFA Nat := '+lean_dfa(D),'',f'private def c{r} : Array Row := '+fixedpoint(r,D),'',
              f'theorem m{r} : GapBasin.Models d{r} {r} := certified _ _ (by decide) rfl c{r} (by decide +kernel)','']
    out+=['def machine : Nat → DFA Nat']+[f'  | {r} => d{r}' for r in range(8)]+['  | _ => d8','',
      'theorem models_machine (r : Fin 9) : GapBasin.Models (machine r) r := by',
      '  obtain ⟨r,h⟩ := r',
      '  have e : '+' ∨ '.join('r='+str(i) for i in range(9))+' := by omega',
      '  rcases e with '+'|'.join(['h']*9)+' <;> subst r']+[f'  · exact m{r}' for r in range(9)]
    states=[(0,)*9];ids={states[0]:0};edges=[]
    for s in states:
        pair=[]
        for b in (0,1):
            t=tuple(D[v][b] for D,v in zip(machines,s))
            if t not in ids:ids[t]=len(states);states.append(t)
            pair.append(ids[t])
        edges.append(pair)
    size=len(states)
    out+=['',f'abbrev Joint := Fin {size}','','def jointEdge (s : Joint) (b : Bool) : Joint :=',
          '  if b then '+arr(str(b) for a,b in edges)+'[s] else '+arr(str(a) for a,b in edges)+'[s]','',
          'def coord (s : Joint) (r : Fin 9) : Nat :=',
          '  ('+arr(arr(map(str,s)) for s in states)+'[s])[r]!','',
          'theorem coord_start : ∀ r : Fin 9, coord 0 r = (machine r).start := by decide +kernel','',
          'theorem coord_step : ∀ (s : Joint) (b : Bool) (r : Fin 9),',
          '    coord (jointEdge s b) r = (machine r).edge (coord s r) b := by decide +kernel','',
          'def jointRun (s : Joint) : Word → Joint',
          '  | [] => s','  | b::w => jointRun (jointEdge s b) w','',
          'theorem joint_correct (s : Joint) (r : Fin 9) (w : Word) :',
          '    (machine r).run (coord s r) w = (machine r).final (coord (jointRun s w) r) := by',
          '  induction w generalizing s with','  | nil => rfl','  | cons b w ih =>',
          '    change (machine r).run ((machine r).edge (coord s r) b) w = _',
          '    rw [← coord_step]; exact ih _','',
          'def bit (s : Joint) (r : Fin 9) := (machine r).final (coord s r)','',
          'theorem two_flags : ∀ s : Joint, (∃ r : Fin 9, bit s r = true) ↔',
          '    bit s 3 = true ∨ bit s 6 = true := by decide +kernel','',
          'theorem flag_stops (r : Fin 9) (w : Word) : bit (jointRun 0 w) r = true ↔ Stops r w := by',
          '  rw [bit, ← joint_correct, coord_start]','  exact models_machine r w','',
          'theorem two_rules (w : Word) : (∃ r : Fin 9, Stops r w) ↔ Stops 3 w ∨ Stops 6 w := by',
          '  simpa only [flag_stops, show ((3 : Fin 9) : Nat) = 3 from rfl, show ((6 : Fin 9) : Nat) = 6 from rfl] using two_flags (jointRun 0 w)','',
          'end GapBasin','']
    (here/'BasinMachines.lean').write_text('\n'.join(out))

if __name__=='__main__':main()

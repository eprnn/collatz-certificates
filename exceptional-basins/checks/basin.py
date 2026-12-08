"""Finite automata for the auxiliary-rule avoidance basins of the canonical YAH simulation."""
from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
TARGETS=('f0','f1','f2','t0','t1','t2','L0','L1','L2')
CLAIMED=(4,2,1,6,4,7,2,4,4)
WAIT=-1
MIDDLE=(TARGETS[:3],TARGETS[3:6])


def digit(s, bit, start, r):
    # The final stage only tests whether the last successor is a power of two.
    for i in range(start,len(s)):
        if i==len(s)-1:
            return bit==0
        c=s[i]
        if c==WAIT:
            if bit:
                s[i]=2
            return True
        if MIDDLE[bit][c]==r:
            return False
        t=3*bit+c
        s[i]=t//2
        bit=t%2
    raise AssertionError('missing final stage')


def final(state,r):
    s=list(state)
    for i in range(len(s)-1):
        c=s[i]
        if c==WAIT:
            return True
        if 'L'+str(c)==r:
            return False
        t=3+c
        while t>1:
            if not digit(s,t%2,i+1,r):
                return False
            t//=2
    return True


def machine(k,r):
    start=(2,)+(WAIT,)*k
    indices={start:0,None:1}
    states=[start,None]
    moves=[]
    accept=[]
    for s in states:
        accept.append(s is not None and final(s,r))
        row=[]
        for bit in (0,1):
            t=None
            if s is not None:
                nxt=list(s)
                if digit(nxt,bit,0,r):
                    t=tuple(nxt)
            if t not in indices:
                indices[t]=len(states)
                states.append(t)
            row.append(indices[t])
        moves.append(row)
    return minimize(moves,accept)


def minimize(tr,yes):
    part=[int(x) for x in yes]
    while True:
        ids={}
        new=[]
        for i,(l,r) in enumerate(tr):
            signature=(yes[i],part[l],part[r])
            if signature not in ids: ids[signature]=len(ids)
            new.append(ids[signature])
        if new==part:break
        part=new
    size=max(part)+1
    moves=[None]*size
    accept=[False]*size
    for i,(l,r) in enumerate(tr):
        moves[part[i]]=[part[l],part[r]]
        accept[part[i]]=yes[i]
    assert part[0]==0
    return moves,accept


def counts(tr,yes,k):
    curr=Counter({0:1})
    out=[0,1]
    for _ in range(k-1):
        out.append(sum(v for i,v in curr.items() if yes[i]))
        nxt=Counter()
        for i,v in curr.items():
            l,r=tr[i]
            nxt[l]+=v
            nxt[r]+=v
        curr=nxt
    return out


def trim(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return p


def divide(p,q):
    p=trim(p)
    q=trim(q)
    div=[Q(0)]*max(0,(len(p)-len(q)+1))
    while p and len(p)>=len(q):
        s=len(p)-len(q)
        c=Q(p[-1])/q[-1]
        div[s]=c
        for i,f in enumerate(q):p[s+i]-=c*f
        p=trim(p)
    return trim(div),p


def reduced(num,den):
    a,b=num,den
    while b:
        _,r=divide(a,b)
        a,b=b,r
    n,nr=divide(num,a)
    d,dr=divide(den,a)
    assert not nr and not dr
    n=[x/d[0] for x in n]
    d=[x/d[0] for x in d]
    assert all(x.denominator==1 for x in n+d)
    return list(map(int,n)),list(map(int,d))


def derive(seq):
    # Berlekamp-Massey over Q. The later exact Cayley-Hamilton check certifies the result.
    c=[Q(1)]
    b=[Q(1)]
    L=0
    skip=1
    last=Q(1)
    for n,v in enumerate(seq):
        diff=v+sum(c[i]*seq[n-i] for i in range(1,len(c)) if i<=n)
        if diff==0:
            skip+=1
            continue
        old=c.copy()
        if len(c)<len(b)+skip:c+=([Q(0)]*(len(b)+skip-len(c)))
        for i,w in enumerate(b):c[i+skip]-=diff/last*w
        if 2*L<=n:
            L=n+1-L;b=old;last=diff;skip=1
        else:skip+=1
    c=trim(c)
    num=trim([sum(c[i]*seq[n-i] for i in range(min(n+1,len(c)))) for n in range(len(seq))])
    return reduced(num,c)


def exact_rational(tr,yes):
    size=len(tr)
    seq=counts(tr,yes,4*size+25)
    p,q=derive(seq[:2*size+12])
    assert q[0]==1
    vals=[sum(q[i]*seq[n-i] for i in range(min(n+1,len(q)))) for n in range(len(seq))]
    assert trim(vals)==p
    # From n >= 2+deg(q), this residual is one vector times M^k times a second vector.
    # size consecutive zeros there force every subsequent residual to be zero.
    assert len(seq)-max(len(p),2+len(q)-1)>=size
    return p,q


def factor(q):
    # Every denominator in this finite family uses these four cyclotomic factors.
    cycl={1:[1,-1],2:[1,1],3:[1,1,1],6:[1,-1,1]}
    factors={}
    for d,f in cycl.items():
        while len(q)>=len(f):
            v,rem=divide(q,f)
            if rem:break
            q=v
            factors[d]=factors.get(d,0)+1
    assert q==[1],q
    return factors


def union_machine(machines):
    initial=(0,)*len(machines)
    states=[initial]
    ids={initial:0}
    moves=[]
    yes=[]
    for s in states:
        mask={r for r,(tr,accept),v in zip(TARGETS,machines,s) if accept[v]}
        assert bool(mask)==bool(mask.intersection({'t0','L0'}))
        assert ('t0' in mask and 'L0' in mask)==('f1' in mask)==('f0' in mask)
        yes.append(bool(mask))
        row=[]
        for bit in (0,1):
            t=tuple(tr[v][bit] for (tr,_),v in zip(machines,s))
            if t not in ids:
                ids[t]=len(states)
                states.append(t)
            row.append(ids[t])
        moves.append(row)
    print('Joint product',len(states),'reachable states')
    return minimize(moves,yes)


def evaluate():
    data={}
    machines=[machine(k,r) for k,r in zip(CLAIMED,TARGETS)]
    for r,(tr,a) in zip(TARGETS+('any',),machines+[union_machine(machines)]):
        p,q=exact_rational(tr,a)
        fac=factor(q)
        print(r,'states',len(tr),'num',[(j,v) for j,v in enumerate(p) if v],
              'denPhi',fac,'counts',counts(tr,a,20),flush=True)
        data[r]=dict(transition=tr,accept=[i for i in range(len(a)) if a[i]],
                     numerator=p,denominator=q,cyclotomic=fac)
    return data


if __name__=='__main__':
    df=evaluate()
    Path(__file__).with_name('automata.json').write_text(json.dumps(df,indent=2)+'\n')

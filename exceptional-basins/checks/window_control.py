"""Decide existence of k consecutive odd-source sweeps avoiding one rule.
A synchronous product operates on interior binary digits of the first source.
Each multiplier strips output powers of two before the following multiplier.
No minimization or iteration of preimage languages is used.
"""
from collections import deque

MIDDLE = (('f0','f1','f2'),('t0','t1','t2'))
TARGETS=('f0','f1','f2','t0','t1','t2','L0','L1','L2')
WITNESSES=(25,3,3,9,9,4865,3,73,43)
CLAIMED=(4,2,1,6,4,7,2,4,4)
WAIT=-1

def digit(states, bit, start, forbidden):
    for i in range(start,len(states)):
        carry=states[i]
        if carry==WAIT:
            if bit:
                states[i]=2
            return True
        if MIDDLE[bit][carry]==forbidden:
            return False
        product=3*bit+carry
        states[i]=product//2
        bit=product%2
    return True

def finish(states, forbidden):
    states=list(states)
    for i in range(len(states)):
        carry=states[i]
        if carry==WAIT or 'L'+str(carry)==forbidden:
            return False
        # The source's leading 1 contributes 3+carry. Send the remaining
        # low bits normally; its high 1 will be handled at the next boundary.
        s=3+carry
        while s>1:
            if not digit(states,s%2,i+1,forbidden):
                return False
            s//=2
    return True

def literal_run(n,k,forbidden):
    rules={'fR':'R','tR':'2R','f0':'0f','f1':'0t','f2':'1f',
           't0':'1t','t1':'2f','t2':'2t','L0':'Lt','L1':'Lff','L2':'Lft'}
    def word(v):
        return 'L'+bin(v)[3:].translate(str.maketrans('01','ft'))+'R'
    trace=[]
    for _ in range(k):
        assert n>1 and n%2==1
        w=word(n)
        trace.append(n)
        while True:
            i=next(i for i in range(len(w)-1) if w[i:i+2] in rules)
            lhs=w[i:i+2]
            assert lhs!=forbidden,(n,lhs)
            w=w[:i]+rules[lhs]+w[i+2:]
            if not any(c in w for c in '012'):
                break
        q=(3*n+1)//2
        assert w==word(q)
        n=q//(q&-q)
    return trace,n

def emptiness(k,forbidden):
    init=(2,)+(WAIT,)*(k-1)
    queue=deque([init])
    paths={init:''}
    transitions=0
    while queue:
        s=queue.popleft()
        if finish(s,forbidden):
            n=int('1'+paths[s][::-1]+'1',2)
            literal_run(n,k,forbidden)
            return n,len(paths),transitions
        for bit in (0,1):
            t=list(s)
            if digit(t,bit,0,forbidden):
                transitions+=1
                t=tuple(t)
                if t not in paths:
                    paths[t]=paths[s]+str(bit)
                    queue.append(t)
    return None,len(paths),transitions

if __name__=='__main__':
    for r,m,n in zip(TARGETS,CLAIMED,WITNESSES):
        trace,endpoint=literal_run(n,m,r)
        found,_,_=emptiness(m,r)
        bad,count,edges=emptiness(m+1,r)
        print(r,m,n,trace,endpoint,'BFS witness',found,'reachable rejecting states',count,
              'live digit edges',edges,flush=True)
        assert found and bad is None

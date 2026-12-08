"""Cross-check each DFA against literal canonical rewrites on every odd n<32768."""
import json
from pathlib import Path
from collections import Counter
from functools import cache

MAP={'fR':'R','tR':'2R','f0':'0f','f1':'0t','f2':'1f',
     't0':'1t','t1':'2f','t2':'2t','L0':'Lt','L1':'Lff','L2':'Lft'}
AUX=set(MAP)-{'fR','tR'}


def canonical(n):
    return 'L'+bin(n)[3:].translate(str.maketrans('01','ft'))+'R'


@cache
def step(n):
    w=canonical(n);used=set()
    while True:
        j=next(j for j in range(len(w)-1) if w[j:j+2] in MAP)
        lhs=w[j:j+2]
        used.add(lhs)
        w=w[:j]+MAP[lhs]+w[j+2:]
        if not any(d in w for d in '012'):break
    q=(3*n+1)//2
    assert w==canonical(q)
    return q//(q&-q),frozenset(used)


def direct(n):
    m=n
    missing=set(AUX)
    for k in range(8):
        if m==1 or not missing:break
        m,used=step(m)
        missing-=used
    assert m==1 or not missing
    return missing


def accepts(n,dfa):
    if n==1:return True
    state=0
    for bit in bin(n)[3:-1][::-1]:
        state=dfa['transition'][state][int(bit)]
    return state in dfa['accept']


if __name__=='__main__':
    df=json.loads(Path(__file__).with_name('automata.json').read_text())
    actual=Counter()
    for n in range(1,32768,2):
        missing=direct(n)
        assert bool(missing)==accepts(n,df['any'])
        for r in AUX:
            assert (r in missing)==accepts(n,df[r]),(r,n)
        actual[n.bit_length()]+=bool(missing)
    for length in range(1,16):
        predicted=(1,1,2,4)[length-1] if length<=4 else (length-1)//6+5
        assert actual[length]==predicted
    print('All nine DFAs and their union matched literal rewrites on 16,384 odd starts below 32768.')
    print('Exceptional counts by bit length 1 through 15:',[actual[i] for i in range(1,16)])

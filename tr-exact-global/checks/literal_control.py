"""Recompute the arbitrary-word maxima and complete winner sets using all literal rewrite choices."""
from functools import cache
from itertools import product

RULES={'fR':'R','f0':'0f','f1':'0t','f2':'1f','t0':'1t','t1':'2f','t2':'2t',
       'L0':'Lt','L1':'Lff','L2':'Lft'}


@cache
def normalize(word):
    options=set()
    for pos in range(len(word)-1):
        rhs=RULES.get(word[pos:pos+2])
        if rhs is not None:
            cost,end=normalize(word[:pos]+rhs+word[pos+2:])
            options.add((cost+1,end))
    if not options:
        return 0,word
    assert len(options)==1,(word,options)
    return options.pop()


def threshold(m):
    t=1
    for i in range(m):
        power=1<<((2*3**i-1).bit_length()-1)
        t=3*max(t,power)
    return t


def ternary(n,m):
    digits=''
    for _ in range(m):
        n,d=divmod(n,3)
        digits=str(d)+digits
    assert n==1
    return digits


def main():
    assert threshold(0)==1 and threshold(1)==3
    for n in range(7):
        heights={w:normalize(w)[0] for w in map(''.join,product('ft012LR',repeat=n))}
        m=max(n-1,0)
        expected=sum((2*3**i-1).bit_length() for i in range(m))
        assert max(heights.values())==expected
        actual={w for w,s in heights.items() if s==expected}
        if n>=3:
            l=threshold(m)
            assert actual=={'L'+ternary(v,m) for v in range(l,2*3**m)}
            assert len(actual)==2*3**m-l
        else:
            assert len(actual)==[1,7,10][n]
        print(f'N={n}: {len(heights)} words, max {expected}, ties {len(actual)}')
    print(f'{normalize.cache_info().currsize} reachable words inspected.')
    normalize.cache_clear()


if __name__=='__main__':
    main()

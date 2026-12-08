"""Finite independent replay of every fR-deleted rewrite choice on short closed inputs."""
from functools import cache
from itertools import product

RULES = {'tR':'2R','f0':'0f','f1':'0t','f2':'1f','t0':'1t','t1':'2f',
         't2':'2t','L0':'Lt','L1':'Lff','L2':'Lft'}


@cache
def normalize(word):
    reachable = set()
    for pos in range(len(word)-1):
        replacement = RULES.get(word[pos:pos+2])
        if replacement is not None:
            dst = word[:pos]+replacement+word[pos+2:]
            length, final = normalize(dst)
            reachable.add((length+1, final))
    if not reachable:
        return 0, word
    assert len(reachable)==1, (word,reachable)
    return reachable.pop()


def scan(payload):
    n,c = 1,0
    for ch in payload:
        if ch in 'ft':
            n=2*n+'ft'.index(ch)
        else:
            c+=n.bit_length()
            n=3*n+int(ch)
    while n>1 and n%2==1:
        c+=n.bit_length()
        n=(3*n+1)//2
    return c,'L'+bin(n)[3:].translate(str.maketrans('01','ft'))+'R'


def champion(m):
    n=(1<<(3**m).bit_length())-1
    digits=''
    while n>1:
        n,d=divmod(n,3)
        digits=str(d)+digits
    assert n==1 and len(digits)==m
    return digits


def main():
    for m in range(6):
        best=-1
        winners=[]
        for payload in map(''.join,product('ft012', repeat=m)):
            cost,endpoint=scan(payload)
            assert normalize('L'+payload+'R')==(cost,endpoint),payload
            if cost>=best:
                if cost>best:
                    winners=[]
                    best=cost
                winners.append(payload)
        assert winners==[champion(m)],(m,winners)
        print(f'payload length {m}: {5**m} inputs, unique maximum {best}, winner {winners[0]!r}')
    print(f'{normalize.cache_info().currsize} distinct reachable words inspected.')
    normalize.cache_clear()


if __name__=='__main__':
    main()

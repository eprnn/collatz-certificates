"""Finite adverse controls using the literal table and an independent path explorer."""
from collections import Counter
from functools import cache
from itertools import product

RULES = {'fR':'R','tR':'2R','f0':'0f','f1':'0t','f2':'1f',
         't0':'1t','t1':'2f','t2':'2t','L0':'Lt','L1':'Lff','L2':'Lft'}
CORE = {'f1','f2','t0','t1'}
ALL = set(RULES)
ALPHABET = 'ft012LR'


def rectangles(r, a, b):
    # Evaluate mixed-radix digits of r/5, processing the most significant first.
    def encode(radices):
        residue = r
        word = []
        for radix in radices:
            digit, residue = divmod(radix * residue, 5)
            word.append(('ft' if radix == 2 else '012')[digit])
        return ''.join(word)
    src = encode([2]*a + [3]*b)
    target = encode([3]*b + [2]*a)
    word = src
    for j in range(b):
        for i in reversed(range(a)):
            pos = i+j
            label = word[pos:pos+2]
            assert label in CORE
            word = word[:pos]+RULES[label]+word[pos+2:]
    assert word == target


def lower_examples():
    for a,b,r in product(range(13),range(13),range(1,5)):
        rectangles(r,a,b)
    word = 'fftt0121'
    for pos,label in zip((3,2,1,0,4,3,2,1,5,4,3,2,6,5,4,3),
                         't0 t1 f2 f1 t1 f2 f1 t0 f2 f1 t0 t1 f1 t0 t1 f2'.split()):
        assert word[pos:pos+2] == label
        word = word[:pos] + RULES[label] + word[pos+2:]
    assert word == '0121fftt'
    print('Four phases, every rectangle up to 12 by 12, and explicit sixteen-step periodic return checked.')


def degrees():
    counts = Counter()
    for flags in product((False,True),repeat=11):
        kept = {rule for rule,flag in zip(RULES,flags) if flag}
        if not kept: typ='empty'
        elif kept==ALL: typ='full'
        elif 'f0' in kept or 't2' in kept or CORE<=kept: typ='quadratic'
        else: typ='linear'
        counts[typ]+=1
    assert counts=={'empty':1,'linear':479,'quadratic':1567,'full':1}
    print('All 2048 literal subsets classified independently: 1 empty, 479 linear, 1567 quadratic, 1 full.')


def explore(allowed, linear):
    visiting=set()
    @cache
    def maximum(word):
        assert word not in visiting, ('cycle in bounded experiment',word)
        visiting.add(word)
        steps=events=0
        for i in range(len(word)-1):
            rule=word[i:i+2]
            if rule not in allowed:
                continue
            dst=word[:i]+RULES[rule]+word[i+2:]
            length,boundary=maximum(dst)
            steps=max(steps,1+length)
            events=max(events,int('L' in rule or 'R' in rule)+boundary)
        visiting.remove(word)
        return steps,events
    for n in range(5):
        for source in product(ALPHABET,repeat=n):
            w=''.join(source)
            steps,events=maximum(w)
            assert steps<=801*n*(n+1)
            assert events<=25*n
            if linear:
                assert steps<=104*n
    maximum.cache_clear()


def main():
    degrees()
    lower_examples()
    for ban in sorted(ALL):
        explore(ALL-{ban},False)
    for ban in sorted(CORE):
        explore(ALL-{'f0','t2',ban},True)
    print('All literal schedules from every word of length at most four checked for 11 single deletions and the 4 maximal linear subsystems.')


if __name__ == '__main__':
    main()

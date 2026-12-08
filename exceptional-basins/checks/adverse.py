"""Direct complete eleven-rule traces for a bounded input interval and two sharp witnesses."""
import json
from functools import cache
from pathlib import Path
from literal_check import AUX, MAP, accepts, canonical


@cache
def arithmetic_step(n):
    word = canonical(n)
    trace = []
    while True:
        j = next(i for i in range(len(word) - 1) if word[i:i+2] in MAP)
        rule = word[j:j+2]
        trace.append(rule)
        word = word[:j] + MAP[rule] + word[j+2:]
        if all(d not in word for d in '012'):
            break
    nxt = n//2 if n%2==0 else (3*n+1)//2
    assert word == canonical(nxt)
    return nxt, frozenset(trace)


def complete(n, memo):
    work = []
    seen = set()
    while n not in memo:
        assert n not in seen, ('bounded test encountered a cycle', n)
        seen.add(n)
        nxt, used = arithmetic_step(n)
        work.append((n, used))
        n = nxt
    used = memo[n]
    for n, step in reversed(work):
        used = used | step
        memo[n] = used
    return used


def odd_updates(n, k):
    events = []
    for _ in range(k):
        assert n > 1 and n%2==1
        nxt, used = arithmetic_step(n)
        events.append((n,used))
        n = nxt//(nxt & -nxt)
    return n, events


def main():
    df = json.loads(Path(__file__).with_name('automata.json').read_text())
    memo = {1:frozenset()}
    for n in range(1,8193):
        used = complete(n,memo)
        u = n//(n & -n)
        for r in AUX:
            assert (r not in used)==accepts(u, df[r]),(r,n)
        assert ('fR' not in used)==(n==1)
        assert ('tR' not in used)==(u==1)
        assert bool(set(MAP)-used)==accepts(u,df['any'])
    after_six, six = odd_updates(9,6)
    assert [n for n,_ in six] == [9,7,11,17,13,5] and after_six==1
    assert all('t0' not in used for _,used in six)
    after_seven, seven = odd_updates(4865,7)
    assert [n for n,_ in seven] == [4865,3649,2737,2053,385,289,217] and after_seven==163
    assert all('t2' not in used for _,used in seven)
    assert 't2' in arithmetic_step(after_seven)[1]
    print('All eleven omissions matched on complete literal paths for positive starts 1 through 8192.')
    print('Sharp controls: 9 reaches 1 in six odd updates without t0; 4865 misses t2 for seven then uses it at 163.')


if __name__ == '__main__':
    main()

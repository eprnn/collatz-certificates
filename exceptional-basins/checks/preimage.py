"""Generate minimized preimage candidates and finite bisimulation certificates.

The generated Lean files independently check every start, edge and accepting bit.
The generator and the minimization algorithm need not be trusted.
"""
from pathlib import Path


OUT = Path(__file__).parent
GAPS = [4, 2, 1, 6, 4, 7, 2, 4, 4]
WITNESSES = [25, 3, 3, 9, 9, 4865, 3, 73, 43]


def minimize(edges, finals):
    groups = list(map(int, finals))
    while True:
        ranks = {}
        new = [ranks.setdefault((finals[i], groups[a], groups[b]), len(ranks))
               for i, (a, b) in enumerate(edges)]
        if groups == new:
            break
        groups = new
    nodes = [None] * (1 + max(groups))
    for i, (a, b) in enumerate(edges):
        nodes[groups[i]] = (groups[a], groups[b], finals[i])
    return nodes, groups


def preimage(nodes, r):
    def emit(seen, q, b):
        return (True, nodes[q][b]) if seen else (bool(b), q)

    def edge(state, b):
        core, _ = state
        if core is None:
            return None, False
        c, seen, q = core
        accept = False
        if b and 6 + c != r:
            seen1, q1 = seen, q
            high = 3 + c
            while high:
                seen1, q1 = emit(seen1, q1, high % 2)
                high //= 2
            accept = nodes[q1][2]
        z = 3 * b + c
        if z == r:
            return None, accept
        after, next_q = emit(seen, q, z % 2)
        return (z // 2, after, next_q), accept

    start = ((2, False, 0), False)
    reach = [start]
    ids = {start: 0}
    edges = []
    for st in reach:
        pair = []
        for b in (0, 1):
            v = edge(st, b)
            if v not in ids:
                ids[v] = len(reach)
                reach.append(v)
            pair.append(ids[v])
        edges.append(pair)
    small, groups = minimize(edges, [s[1] for s in reach])
    return small, list(zip(reach, groups, edges))


def boolean(b):
    return 'true' if b else 'false'


def arr(items):
    return '#[\n  ' + ',\n  '.join(items) + '\n]'


def row(record):
    (core, last), group, (left, right) = record
    t = 'none' if core is None else f'some ⟨{core[0]}, {boolean(core[1])}, {core[2]}⟩'
    return f'⟨⟨{t}, {boolean(last)}⟩, {group}, {left}, {right}⟩'


def generate(r):
    nodes = [(0, 0, True)]
    prev = 'allWords'
    lines = ['import GapCert', '', 'set_option maxRecDepth 65536',
             'set_option maxHeartbeats 0', '', 'namespace Gap', '',
             f'namespace R{r}', '', f'private theorem m0 : Models allWords {r} 0 := matches_zero _', '']
    for level in range(1, GAPS[r] + 2):
        nodes, cert = preimage(nodes, r)
        small = f'd{level}'
        if level == GAPS[r] + 1:
            assert nodes == [(0, 0, False)]
            small = 'emptyDFA'
        else:
            table = arr(f'⟨{a}, {b}, {boolean(f)}⟩' for a, b, f in nodes)
            lines += [f'private def {small} : DFA Nat := tab {table}', '']
        lines += [f'private def c{level} : Array Row := ' + arr(row(x) for x in cert), '',
                  f'private theorem t{level} : check {prev} {small} {r} c{level} = true := by decide +kernel', '',
                  f'private theorem m{level} : Models {small} {r} {level} :=',
                  f'  matches_step m{level-1} c{level} t{level}', '']
        prev = small
    k = GAPS[r]
    n = WITNESSES[r]
    lines += [f'theorem upper (w : Word) : avoids {r} {k+1} w = false := none_of_matches m{k+1} w', '',
              f'theorem lower : avoids {r} {k} (bits ({n}/2)) = true := by decide +kernel', '',
              f'end R{r}', '', 'end Gap', '']
    OUT.joinpath(f'GapRule{r}.lean').write_text('\n'.join(lines))


if __name__ == '__main__':
    for rule in range(9):
        generate(rule)

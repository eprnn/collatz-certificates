"""Test exact heights and all ties by examining every allowed step from every source up to size four."""
from itertools import product
from literal_control import RULES, normalize

def main():
    for n,(peak,ties) in enumerate([(0,1),(0,7),(1,10),(6,1),(25,1)]):
        heights={w:normalize(w)[0] for w in map(''.join,product('ft012LR',repeat=n))}
        top=max(heights.values())
        winners={w for w,h in heights.items() if h==top}
        assert top==peak and len(winners)==ties,(n,top,winners)
        if n==2: assert winners==set(RULES)
        if n==3: assert winners=={'L0R'}
        if n==4: assert winners=={'L20R'}
        print(f'all sources, exact length {n}: {len(heights)} words, maximum {top}, {len(winners)} maximizing words')

if __name__=='__main__':
    main()

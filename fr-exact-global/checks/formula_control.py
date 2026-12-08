"""Cross-check the integer floor sum against the direct scan for all short payloads and long winners."""
from itertools import product
from literal_control import champion, scan


def floor_log_three(j):
    return (3**j).bit_length()-1


def maximum(m):
    if m==0:
        return 0
    k=floor_log_three(m)+1
    prep=sum(k-floor_log_three(i) for i in range(1,m+1))
    odd=sum(k-j+(0 if j==0 else floor_log_three(j)+1) for j in range(k))
    return prep+odd


def main():
    for m in range(7):
        bound=maximum(m)
        word=champion(m)
        for w in map(''.join,product('ft012',repeat=m)):
            score,_=scan(w)
            assert score<=bound and ((score==bound)==(w==word)),(m,w,word)
    for m in range(7,201):
        score,_=scan(champion(m))
        assert score==maximum(m),m
    print('Exact floor sum tested on all 19,531 mixed payloads through length 6 and every winning payload through length 200.')


if __name__=='__main__':
    main()

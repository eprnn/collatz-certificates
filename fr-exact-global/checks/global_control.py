"""Explore every rewrite position for unrestricted words of lengths five and six."""
from itertools import product

from literal_control import champion, normalize


def main():
    for length, expected_height in [(5, 40), (6, 78)]:
        best = -1
        winners = []
        for digits in product("ft012LR", repeat=length):
            word = "".join(digits)
            height, _ = normalize(word)
            if height > best:
                best = height
                winners = [word]
            elif height == best:
                winners.append(word)
        wanted = "L" + champion(length - 2) + "R"
        assert best == expected_height and winners == [wanted], (length, best, winners)
        print(f"all sources, exact length {length}: {7 ** length} words, maximum {best}, unique winner {wanted}")
        normalize.cache_clear()


if __name__ == "__main__":
    main()

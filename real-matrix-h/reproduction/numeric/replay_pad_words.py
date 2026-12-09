#!/usr/bin/env python3
"""Referee replay of Table 'replays' (Lemma pads(3)). Builds B_q, S_j from the paper's definitions with exact
integers, runs the literal letter-by-letter rewriter replay.c, and compares: final word == S_{j+k}, firing counts,
history == (a b^q)^{kT}, total carries vs the paper's table and vs a closed form (inversion count).
Also checks the value identity used in the proof. Output: replay_out.json + stdout."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PAPER_ROWS = [  # q, j, k, prefix W, ffR, tttR, carries (Table 'replays')
    (3, 1, 2, "", 276, 828, 5862378),
    (3, 2, 1, "", 138, 414, 3664383),
    (3, 1, 3, "tf01", 414, 1242, 10993149),
    (3, 2, 2, "2t0f", 276, 828, 8795154),
    (4, 1, 1, "", 1649, 6596, 513904254),
    (5, 1, 1, "", 720, 3600, 145397880),
]


def order(a, n):
    t, x = 1, a % n
    while x != 1:
        x = x * a % n; t += 1
    return t


def pad(q):
    tau, beta = 2 * q + 1, 3 * q + 2
    D = 3 ** tau - 2 ** beta; num = 4 * (9 ** q - 8 ** q); k0 = num % D
    T = order(pow(3, tau, D), D)
    return dict(q=q, tau=tau, beta=beta, D=D, num=num, k0=k0, T=T, M=T * tau, bblk=T * beta)


def spell(x, base, n, digits):
    out = []
    for _ in range(n):
        out.append(digits[x % base]); x //= base
    assert x == 0
    return "".join(reversed(out))


def S(p, j):
    c = (p["k0"] * 3 ** (j * p["M"]) - p["num"])
    assert c % p["D"] == 0
    c //= p["D"]
    assert 0 < c < 3 ** (j * p["M"])
    return spell(c, 3, j * p["M"], "012"), c


def Bq(p):
    x = p["k0"] * (2 ** p["bblk"] - 1)
    assert x % p["D"] == 0
    return spell(x // p["D"], 2, p["bblk"], "ft")


def value(w, head):  # mixed-radix value, head value given (1 behind L)
    v = head
    for ch in w:
        v = 2 * v + (ch == "t") if ch in "ft" else 3 * v + int(ch)
    return v


def closed_form_carries(p, j, k):
    nB = k * p["bblk"]
    tot = nB * j * p["M"]
    r = nB
    for _ in range(k * p["T"]):
        r -= 2; tot += r               # a: one trit crosses the r remaining bits
        for _ in range(p["q"]):
            r -= 3; tot += 2 * r       # b: two trits cross the r remaining bits
    assert r == 0
    return tot


def replay(scratch):
    exe = scratch / "replay"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c99", "-O2", "-o", exe, HERE / "replay.c"], check=True)
    out, mism = [], []
    for q, j, k, Wp, ff_p, ttt_p, car_p in PAPER_ROWS:
        p = pad(q)
        B = Bq(p); Sj, cj = S(p, j); Sjk, cjk = S(p, j + k)
        # P_q S_j = S_{j+1} and prefix property (Lemma pads(2))
        Pq = spell(p["k0"] * (3 ** p["M"] - 1) // p["D"], 3, p["M"], "012")
        assert S(p, j + 1)[0] == Pq + Sj
        # value identity of the proof: N(L W B^k S_j) - xi = 2^(k bblk) 3^(jM) (X + k0/D), as an integer identity times D
        X = value(Wp, 1)
        Nin = value(Wp + B * k + Sj, 1)
        assert p["D"] * Nin + p["num"] == 2 ** (k * p["bblk"]) * 3 ** (j * p["M"]) * (p["D"] * X + p["k0"])
        # value-level: applying H along (a b^q)^{kT} to the value gives the value of L W S_{j+k}
        v = Nin
        for _ in range(k * p["T"]):
            assert v % 4 == 0; v = 3 * v // 4
            for _ in range(q):
                assert v % 8 == 7; v = (9 * v + 1) // 8
        assert v == value(Wp + Sjk, 1)
        fin, fout, fh = (scratch / x for x in ("in.txt", "out.txt", "hist.txt"))
        fin.write_text(B * k + Sj)
        r = subprocess.run([exe, fin, fout, fh], capture_output=True, text=True)
        if r.returncode != 0:
            mism.append(f"q={q} j={j} k={k} W={Wp!r}: literal run failed: {r.stderr.strip()}")
            continue
        c = dict(line.rsplit(" ", 1) for line in r.stdout.strip().splitlines())
        c = {a: int(b) for a, b in c.items()}
        final = fout.read_text()
        hist = fh.read_text()
        row = dict(q=q, j=j, k=k, W="L" + Wp, T=p["T"], M=p["M"], bblk=p["bblk"], ffR=c["ffR->0R"], tttR=c["tttR->22R"],
                   carries=c["carries"], per_carry={x: c[x] for x in c if "->" in x and x[0] in "ft" and len(x) == 6},
                   final_equals_target=("L" + Wp + final + "R") == ("L" + Wp + Sjk + "R"), history_ok=hist == ("a" + "b" * q) * (k * p["T"]),
                   closed_form=closed_form_carries(p, j, k), left_rules=c["left"], paper=(ff_p, ttt_p, car_p))
        out.append(row)
        print(row)
        if not row["final_equals_target"]: mism.append(f"q={q} j={j} k={k}: final word differs from S_(j+k)")
        if row["left_rules"] != 0: mism.append(f"q={q} j={j} k={k}: nonzero left firings")
        if not row["history_ok"]: mism.append(f"q={q} j={j} k={k}: history is not (a b^q)^(kT)")
        if (row["ffR"], row["tttR"]) != (k * p["T"], k * q * p["T"]): mism.append(f"q={q} j={j} k={k}: firing counts {row['ffR']},{row['tttR']} vs kT, kqT")
        if (row["ffR"], row["tttR"], row["carries"]) != (ff_p, ttt_p, car_p): mism.append(f"q={q} j={j} k={k}: table ({ff_p},{ttt_p},{car_p}) vs mine ({row['ffR']},{row['tttR']},{row['carries']})")
        if row["carries"] != row["closed_form"]: mism.append(f"q={q} j={j} k={k}: closed form {row['closed_form']} vs literal {row['carries']}")
    print("MISMATCHES:", mism)
    if mism:
        raise SystemExit(1)
    dest = HERE / "out"
    dest.mkdir(exist_ok=True)
    (dest / "replay_pad_words.json").write_text(json.dumps({"rows": out}, indent=2) + "\n")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="hreplay_") as scratch:
        replay(Path(scratch))

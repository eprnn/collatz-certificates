#!/usr/bin/env python3
"""Referee recomputation of the pad table (Table 'pads'), Lemma pads(1)-(2) claims,
band probabilities of Lemma pads(4), and comparison with data/figure1_summary.json.
Written from the paper's text alone; exact integer arithmetic. Output: pads_out.json + stdout."""
import json
import math
from pathlib import Path
from fractions import Fraction

HERE = Path(__file__).resolve().parent


def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mult_order(a, n):
    """Order of a modulo n (gcd(a,n)=1), via the Carmichael exponent."""
    assert math.gcd(a, n) == 1
    fn = factor(n)
    lam = 1
    for p, e in fn.items():
        if p == 2:
            l = 1 if e == 1 else (2 if e == 2 else 2 ** (e - 2))
        else:
            l = (p - 1) * p ** (e - 1)
        lam = lam * l // math.gcd(lam, l)
    o = lam
    for p in factor(lam):
        while o % p == 0 and pow(a, o // p, n) == 1:
            o //= p
    assert pow(a, o, n) == 1
    return o, fn


def pad(q):
    tau, beta = 2 * q + 1, 3 * q + 2
    D = 3 ** tau - 2 ** beta
    num = 4 * (9 ** q - 8 ** q)
    k0 = num % D
    T, fD = mult_order(pow(3, tau, D), D)
    T2, _ = mult_order(pow(2, beta, D), D)
    M, bblk = T * tau, T * beta
    r = dict(q=q, tau=tau, beta=beta, ratio=round(beta / tau, 4), D=D, num=num, k0=k0, T=T,
             M=M, bblk=bblk, factors_D={str(p): e for p, e in fD.items()},
             three_tau_mod_D=pow(3, tau, D))
    # Lemma pads(1), with N = q (the largest N allowed for this q; for q = 3 also N = 1, 2, 3)
    N = q
    chk = {
        "gcd(D,6)=1": math.gcd(D, 6) == 1,
        "num-D=9^q": num - D == 9 ** q,
        "gcd(k0,D)=1": math.gcd(k0, D) == 1,
        "D>2^N-1": D > 2 ** N - 1,
        "T>=2": T >= 2,
        "ord(3^tau)=ord(2^beta)": T == T2,
        "3^M>D*2^N": 3 ** min(M, (D * 2 ** N).bit_length()) > D * 2 ** N,
        "2^bblk>D*2^N": 2 ** min(bblk, (D * 2 ** N).bit_length()) > D * 2 ** N,
        "D|3^M-1": pow(3, M, D) == 1,
        "D|2^bblk-1": pow(2, bblk, D) == 1,
        "pad ratio in (3/2, log2 3)": Fraction(3, 2) < Fraction(beta, tau) and 2 ** beta < 3 ** tau,
        "0<k0<D": 0 < k0 < D,
    }
    # c_j mod 3 for j = 1..3 without building huge integers: c_j = (k0*3^(jM) - num)/D.
    # Work modulo 3*D: (k0*3^(jM) - num) mod 3D, divide by D.
    cmods = []
    for j in (1, 2, 3):
        x = (k0 * pow(3, j * M, 3 * D) - num) % (3 * D)
        assert x % D == 0
        cmods.append((x // D) % 3)
    chk["c_j=2 mod 3 (j=1,2,3)"] = cmods == [2, 2, 2]
    r["checks"] = chk
    return r


def bands(j):
    lo, hi = 3 ** (j - 1), 2 * 3 ** (j - 1)
    cnt = [0, 0, 0]
    for Mv in range(lo, hi):
        k = Mv.bit_length() - 1
        for v in (0, 1, 2):
            d = (3 * Mv + v) // (1 << k) - 3
            assert 0 <= d <= 2
            cnt[d] += 1
    tot = 3 * (hi - lo)
    return [Fraction(c, tot) for c in cnt]


def main():
    out = {"pads": [], "bands": [], "mismatch": []}
    paper_table = {  # q: (tau, beta, ratio, D, k0, T, M, bblk) as printed in Table 'pads'
        3: (7, 11, 1.5714, 139, 34, 138, 966, 1518),
        4: (9, 14, 1.5556, 3299, 3262, 1649, 14841, 23086),
        5: (11, 17, 1.5455, 46075, 12974, 720, 7920, 12240),
        6: (13, 20, 1.5385, 545747, 531441, 272873, 3547349, 5457460),
        7: (15, 23, 1.5333, 5960299, 4782969, 594604, 8919060, 13675892),
        8: (17, 26, 1.5294, 62031299, 43046721, 6742505, 114622585, 175305130),
    }
    proof_residues = {3: 102, 4: 3188, 5: 38922, 6: 502829, 7: 2428309, 8: 5077565}  # proof of Lemma pads(1)
    for q in range(3, 15):
        r = pad(q)
        out["pads"].append(r)
        mine = (r["tau"], r["beta"], r["ratio"], r["D"], r["k0"], r["T"], r["M"], r["bblk"])
        bad = [k for k, v in r["checks"].items() if not v]
        print(f"q={q:2d} tau={r['tau']} beta={r['beta']} ratio={r['ratio']} D={r['D']} k0={r['k0']} T={r['T']} "
              f"M={r['M']} bblk={r['bblk']} 3^tau mod D={r['three_tau_mod_D']} D={r['factors_D']} FAILED={bad}")
        if bad:
            out["mismatch"].append(f"q={q}: lemma check failed {bad}")
        if q in paper_table and mine != paper_table[q]:
            out["mismatch"].append(f"q={q}: table row {paper_table[q]} vs mine {mine}")
        if q in proof_residues and proof_residues[q] != r["three_tau_mod_D"]:
            out["mismatch"].append(f"q={q}: proof residue {proof_residues[q]} vs mine {r['three_tau_mod_D']}")
    p14 = out["pads"][-1]
    if (p14["D"], p14["T"]) != (51038191320467, 21992720085):
        out["mismatch"].append(f"q=14: paper D,T = (51038191320467, 21992720085) vs mine {(p14['D'], p14['T'])}")
    # k0 = 9^q when 9^q < D (remark for the report)
    out["k0_is_9^q"] = {r["q"]: r["k0"] == 9 ** r["q"] for r in out["pads"]}
    # data file comparison
    data = json.loads((HERE / "author" / "data" / "figure1_summary.json").read_text())
    for d in data["pads"]:
        m = next(r for r in out["pads"] if r["q"] == d["q"])
        for key in ("tau", "beta", "D", "num", "k0"):
            if d[key] != m[key]:
                out["mismatch"].append(f"data pads q={d['q']} {key}: {d[key]} vs {m[key]}")
        for figure_key, arithmetic_key in (("T_q", "T"), ("M_q", "M"), ("beta_blk", "bblk")):
            if d[figure_key] != m[arithmetic_key]:
                out["mismatch"].append(f"data pads q={d['q']} {figure_key}: {d[figure_key]} vs {m[arithmetic_key]}")
    out["data_pad_keys"] = sorted(data["pads"][0].keys())
    # bands
    gmin = None
    for j in range(5, 14):
        p = bands(j)
        out["bands"].append({"j": j, "p": [float(x) for x in p], "p_exact": [str(x) for x in p]})
        d = next(b for b in data["bands"] if b["j"] == j)
        for c in range(3):
            if abs(float(p[c]) - d[f"p{c}"]) > 1e-12:
                out["mismatch"].append(f"band j={j} c={c}: data {d[f'p{c}']} vs mine {float(p[c])}")
        mn = min(p)
        arg = [c for c in range(3) if p[c] == mn]
        print(f"band j={j}: p={[round(float(x),5) for x in p]} min={float(mn):.5f} argmin={arg}")
        if gmin is None or mn < gmin[0]:
            gmin = (mn, j, arg)
    print("global min", float(gmin[0]), "at j,c =", gmin[1], gmin[2], " analytic 1/5-4/81 =", float(Fraction(1, 5) - Fraction(4, 81)))
    out["band_min"] = {"value": float(gmin[0]), "exact": str(gmin[0]), "j": gmin[1], "argmin": gmin[2]}
    out["p2_always_equals_min"] = all(min(b["p"]) == b["p"][2] for b in out["bands"])
    if not (round(float(gmin[0]), 5) == 0.2081 and gmin[1] == 9 and gmin[2] == [2]):
        out["mismatch"].append(f"band min: paper 0.20810 at (9,2) vs mine {gmin}")
    print("MISMATCHES:", out["mismatch"])
    print("p2 == min for every j (legend series hidden):", out["p2_always_equals_min"])
    if out["mismatch"]:
        raise SystemExit(1)
    (HERE / "out" / "pad_arithmetic.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    (HERE / "out").mkdir(exist_ok=True)
    main()

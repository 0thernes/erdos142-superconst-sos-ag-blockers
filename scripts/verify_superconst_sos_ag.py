#!/usr/bin/env python3
"""Independent Python verification oracle for Pillar 18:
  1. Verifies the > 2 * 10^{64}x (10^{64.31}x) Fourier-Lasserre sharpening + exact 4x4 Vandermonde inverse
  2. Verifies the quadratic hyperplane blocker bounds AG(3,7)<=250 and AG(4,5)<=348 (+ AG(3,5) calibration)
  3. Verifies order-32 extraspecial E2+ vs E2- associativity, exponent 4, order spectra, and right-k-AP counts
  4. Verifies C_27^{boxtimes 4} and C_31^{boxtimes 4} twisted coset forbidden ball |D|=44<48.
"""
from fractions import Fraction
import json, math


def check_vandermonde_and_sos():
    nodes = [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    V = [[x ** j for j in range(4)] for x in nodes]
    Vinv = [
        [Fraction(4), Fraction(-6), Fraction(4), Fraction(-1)],
        [Fraction(-52, 3), Fraction(38), Fraction(-28), Fraction(22, 3)],
        [Fraction(24), Fraction(-64), Fraction(56), Fraction(-16)],
        [Fraction(-32, 3), Fraction(32), Fraction(-32), Fraction(32, 3)],
    ]
    for i in range(4):
        for j in range(4):
            s = sum(V[i][k] * Vinv[k][j] for k in range(4))
            assert s == (1 if i == j else 0)
    norms = [4 * sum(x * x for x in row) for row in Vinv]
    assert max(norms) == 32256

    # Verbatim FourierLasserre.tex at r = 3
    r = 3
    U_orig = 217 ** 6
    A_orig = 343 * U_orig
    D_orig = 6 * 64 * (6912 ** 2) * (24 ** 6)
    C_orig = 64 * U_orig * 512 * (2 * A_orig) * D_orig
    c3_orig = Fraction(3, 16 * C_orig * C_orig)
    assert c3_orig < Fraction(254, 10 ** 111)

    # Exact 14-triple per-panel sharpened bound (t in {1/4, 1/2, 3/4, 1}, eps = 1/12)
    A_sharp = 343 * sum(math.comb(12, k) for k in range(4))
    assert A_sharp == 102557

    def d_extract(s, m):
        return math.factorial(s) * (9 ** s) * (12 ** (2 * m)) * 32256

    C_sharp = Fraction(0)
    for s in range(r):
        for m in range(1, r - s + 1):
            for l in range(1, r - s + 1):
                B = 3 * s * m * l + 3 * (m * (m - 1) // 2) * l + 3 * m * (l * (l - 1) // 2)
                U = sum(math.comb(B, k) for k in range(1, min(B, s + m + l - 1) + 1))
                g = math.isqrt(max(d_extract(s + 1, m - 1) * d_extract(s, l),
                                   d_extract(s, m) * d_extract(s + 1, l - 1))) + 1
                C_sharp += Fraction(3 ** (s + m + l), math.factorial(s) * math.factorial(m) * math.factorial(l) * (2 ** (s + m + l))) * U * (2 * A_sharp) * g

    c3_sharp = Fraction(5, 32 * C_sharp * C_sharp)
    assert c3_sharp > Fraction(516, 10 ** 47)
    lift = c3_sharp / c3_orig
    assert lift > 2 * (10 ** 64)
    return {
        "vandermonde_max_4norm2": int(max(norms)),
        "c3_orig": f"{float(c3_orig):.6e}",
        "c3_sharp": f"{float(c3_sharp):.6e}",
        "lift_log10": round(math.log10(float(lift)), 2),
    }


def check_ag_blockers():
    for b, expected_excess in ((91, 3276), (92, 1255)):
        exc = 8 * b * (b - 1) + 57 * b + 399 * 13 * 49 - (13 + 49) * 57 * b
        assert exc == expected_excess and exc > 0
    for b, expected_excess in ((275, 19250), (276, 8376)):
        exc = 31 * b * (b - 1) + 156 * b + 780 * 55 * 125 - (55 + 125) * 156 * b
        assert exc == expected_excess and exc > 0
    assert 6 * 45 * 44 + 31 * 45 + 155 * 9 * 25 - (9 + 25) * 31 * 45 == 720
    return {"ag37_cap_ub": 250, "ag45_cap_ub": 348}


def check_arf_and_coset():
    def mul_e2(arf, a, b):
        x1, x2, y2, z1 = a & 1, (a >> 2) & 1, (a >> 3) & 1, (a >> 4) & 1
        v1, u2, v2, z2 = (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1, (b >> 4) & 1
        coc = ((x1 & v1) ^ (x2 & v2)) if not arf else ((x1 & v1) ^ (x2 & u2) ^ (x2 & v2) ^ (y2 & v2))
        return ((a ^ b) & 15) | (((z1 ^ z2 ^ coc) & 1) << 4)

    for arf, exp_o2, exp_o4, exp_k4 in ((False, 19, 12, 384), (True, 11, 20, 640)):
        for a in range(32):
            for b in range(32):
                for c in range(32):
                    assert mul_e2(arf, mul_e2(arf, a, b), c) == mul_e2(arf, a, mul_e2(arf, b, c))
            a2 = mul_e2(arf, a, a)
            assert mul_e2(arf, a2, a2) == 0
        o2 = sum(1 for a in range(1, 32) if mul_e2(arf, a, a) == 0)
        o4 = 31 - o2
        assert o2 == exp_o2 and o4 == exp_o4
        k4 = 0
        for a in range(32):
            for d in range(32):
                seq = [a]
                cur = a
                for _ in range(3):
                    cur = mul_e2(arf, cur, d)
                    seq.append(cur)
                if len(set(seq)) == 4:
                    k4 += 1
        assert k4 == exp_k4

    balls = {}
    for m in (27, 31):
        S = set()
        for u1 in (-1, 0, 1):
            for u2 in (-1, 0, 1):
                for u3 in (-1, 0, 1):
                    for u4 in (-1, 0, 1):
                        if (u1, u2, u3, u4) == (0, 0, 0, 0):
                            continue
                        S.add(((u1) % m, (u2 + 2 * u3 + 4 * u4) % m))
        assert len(S) == 44
        balls[str(m)] = len(S)
    return {"e2_arf_verified": True, "coset_balls": balls}


def main():
    out = {
        "fourier_sos": check_vandermonde_and_sos(),
        "ag_blockers": check_ag_blockers(),
        "arf_and_coset": check_arf_and_coset(),
        "status": "ALL_CHECKS_PASSED",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()

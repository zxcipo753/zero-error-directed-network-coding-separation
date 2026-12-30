"""Deterministic finite checks for the four-source network in main.tex.

Run with OMP_NUM_THREADS=1 python3 -B -W error verify.py.
All arithmetic used for the tests is integral or rational.
"""
import os
import re

os.environ["OMP_NUM_THREADS"] = "1"

from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path


def require(test, detail):
    if not test:
        raise AssertionError(detail)


# Keys in the same row of RECEIVERS describe the complete available data.
SOURCE = dict(C=24, X=12, Y=12, K=24)
CHANNEL = dict(A=26, B=24, U=12, V=21, W=24)
INPUT = dict(A="CX", B="CY", U="CXY", V="XY", W="CXYK")
RECEIVERS = {
    "T": ("AB", "CXY"),
    "T_X": ("WCYK", "X"),
    "T_Y": ("WCXK", "Y"),
    "T_C": ("WXYK", "C"),
    "L_A": ("WAU", "K"),
    "L_B": ("WBU", "K"),
    "L_C": ("WCV", "K"),
}
# n, z, p, q, h, i, j, l, s in the order of the boundary-code table
ROWS = {
    "C": (2, 5, 18, 18, 6, 0, 0, 5, 0),
    "X": (2, 6, 18, 19, 5, 0, 1, 5, 0),
    "Y": (2, 6, 19, 18, 5, 1, 0, 4, 0),
    "K": (3, 8, 28, 28, 8, 1, 1, 7, 1),
}
WEIGHT = dict(C=2, X=2, Y=2, K=3)


def weight(rate):
    return sum(rate[v] * WEIGHT[v] for v in SOURCE)


def check_tables():
    """Read the typeset rows themselves when main.tex is present."""
    note = Path(__file__).with_name("main.tex")
    if not note.is_file():
        print("No adjacent main.tex. Running standalone mathematical checks.")
        return
    text = note.read_text(encoding="utf-8")
    compact = re.sub(r"\s+", "", text)
    require("b=(24,12,12,24)" in compact, "source vector")
    require("F(r)=2r_C+2r_X+2r_Y+3r_K" in compact, "printed weights")
    tables = []
    for body in re.findall(r"\\midrule(.*?)\\bottomrule", text, flags=re.S):
        rows = []
        for line in body.strip().splitlines():
            require(line.rstrip().endswith(r"\\"), ("table row", line))
            rows.append([c.strip().replace("$", "") for c in line.rstrip()[:-2].split("&")])
        tables.append(rows)
    require(len(tables) == 5, "five tabular data blocks")
    edges, sinks, words, rows, routes = tables
    require(edges == [[v, ",".join(INPUT[v]), str(c)] for v, c in CHANNEL.items()],
            "printed graph inputs")
    require(sinks == [[v, ",".join(obs), ",".join(req)]
                      for v, (obs, req) in RECEIVERS.items()], "printed graph outputs")
    require([(v, bits) for v, _, bits in words]
            == [(v, "%dn" % cap) for v, cap in CHANNEL.items()], "printed field lengths")
    expected = []
    for v, params in ROWS.items():
        n = params[0]
        lengths = [n*SOURCE[t] - (n//WEIGHT[v] if t == v else 0) for t in SOURCE]
        expected.append([v] + list(map(str, params)) + ["(" + ",".join(map(str, lengths)) + ")"])
    require(rows == expected, "printed boundary parameters and source lengths")
    require([row[0] for row in routes] == [
        r"X\to r,\ X\to g,\ Y\to g", r"g\to r", r"r\to p_A,\ r\to p_W",
        r"r\to p_U,\ r\to p_V,\ r\to T_Y,\ r\to T_C",
        "A and its two outgoing copies", "W and its six outgoing copies"],
        "printed helper paths")
    require([row[2] for row in routes] == [
        "12n", "9", r"12n+9\le12(n+1)", "12n", r"26n+9\le26(n+1)", r"24n+9\le24(n+1)"],
        "printed helper budgets")
    print("Tables OK 5 data blocks in main.tex, including routing budgets")


def check_depth(order, edges, expected):
    depth = {}
    for v in order:
        parents = [a for a, b in edges if b == v]
        require(all(a in depth for a in parents), ("topological order", v))
        depth[v] = max((depth[a]+1 for a in parents), default=0)
    require((len(depth), len(edges), max(depth.values())) == expected, "graph dimensions")


def topology():
    edges = {}
    order = (list(SOURCE) + ["in_" + f for f in INPUT]
             + ["out_" + f for f in INPUT] + list(RECEIVERS))

    def connect(a, b, capacity):
        require(order.index(a) < order.index(b), (a, b))
        require((a, b) not in edges and capacity > 0, (a, b, capacity))
        edges[a, b] = capacity

    for f, inputs in INPUT.items():
        for t in inputs:
            connect(t, "in_" + f, SOURCE[t])
        connect("in_" + f, "out_" + f, CHANNEL[f])
    for name, (obs, demand) in RECEIVERS.items():
        for v in obs:
            if v in SOURCE:
                connect(v, name, SOURCE[v])
            else:
                connect("out_" + v, name, CHANNEL[v])
        require(set(demand).issubset(SOURCE), name)
    check_depth(order, edges, (21, 41, 3))
    require(sum(edges.values()) == 804, "total base capacity")
    require(sum(len(demand) for _, demand in RECEIVERS.values()) == 9, "demand count")
    require({b for a, b in edges if a == "X"} ==
            {"in_A", "in_W", "in_U", "in_V", "T_Y", "T_C"}, "branches carrying X'")
    # Split X into a new source and a relay. Use one positive sample capacity.
    augmented = {("r" if a == "X" else a, b): c for (a, b), c in edges.items()}
    augmented.update({("X", "r"): 12, ("X", "g"): 12, ("Y", "g"): 12, ("g", "r"): 1})
    order = list(SOURCE) + ["g", "r"] + order[len(SOURCE):]
    check_depth(order, augmented, (23, 45, 5))
    for v, copies in (("A", 2), ("W", 6)):
        paths = [("r", "in_"+v), ("in_"+v, "out_"+v)]
        fanout = [(a, b) for a, b in augmented if a == "out_"+v]
        require(len(fanout) == copies, ("index copies", v))
        require(all(augmented[e] >= 9 for e in paths + fanout), "index overhead")
    del augmented["g", "r"]
    check_depth(order, augmented, (23, 44, 4))
    require([a for a, b in augmented if b == "r"] == ["X"], "deleted relay input")
    require(all(a != "g" for a, _ in augmented), "deleted observer")
    rhs = sum(CHANNEL[t] for t in "ABUUVWWW")
    require((weight(SOURCE), rhs, sum(SOURCE.values())) == (168, 167, 72), rhs)
    require(sum(Fraction(WEIGHT[v]*SOURCE[v], 168) for v in SOURCE) == 1,
            "diagonal time sharing")
    copies = (2, 1, 1, 2)
    uses = sum(k * row[0] for k, row in zip(copies, ROWS.values()))
    bits = [uses * SOURCE[i] - k * (ROWS[i][0] // WEIGHT[i])
            for i, k in zip(SOURCE, copies)]
    require(uses == 14 and bits == [334, 167, 167, 334], "14-use concatenation")
    require(12*uses == 168 and all(12*t == 167*b for t, b in zip(bits, SOURCE.values())),
            "72 equal-rate messages")
    require(all(168*n <= 167*(n+1) for n in range(1, 168))
            and 168*168 > 167*169, "unassisted payload threshold")
    near = {t: b - Fraction(1, 9) for t, b in SOURCE.items()}
    require(weight(near) == 167 and min(near.values()) > 0, "nearest point")
    print("DAG OK   21 vertices, 41 edges, 7 sinks, 168 > 167")
    print("Helper graph OK   45 edges before deletion, 44 after, equal rates 167/168")


# An integer bit mask represents the coefficient row of a binary linear form.
def rank(vectors):
    pivots = {}
    for row in vectors:
        while row:
            highest = row.bit_length() - 1
            if highest not in pivots:
                pivots[highest] = row
                break
            row ^= pivots[highest]
    return len(pivots)


def plus(a, b):
    require(len(a) == len(b), ("unequal XOR", len(a), len(b)))
    return [x ^ y for x, y in zip(a, b)]


def collect(data, names):
    return [bit for name in names for bit in data[name]]


def boundary(which, params):
    n, z, p, q, h, i, j, ell, s = params
    lengths = {v: n * cap - (n // WEIGHT[v] if v == which else 0)
               for v, cap in SOURCE.items()}
    require(weight(lengths) == 167 * n, which)
    offsets = iter(1 << t for t in range(sum(lengths.values())))

    def bits(count):
        return [next(offsets) for _ in range(count)]

    Z, P, Q, H = bits(z), bits(p), bits(q), bits(h)
    XP, XH, YQ, YH = bits(p), bits(h), bits(q), bits(h)
    data = dict(C=Z+P+Q+H, X=XP+XH, Y=YQ+YH, K=bits(lengths["K"]))
    require({v: len(x) for v, x in data.items()} == lengths, "source dimensions")
    L, R, J = plus(P, XP), plus(Q, YQ), plus(H, plus(XH, YH))
    ZA, ZB = Z[:i], Z[i:i+j]
    data["A"] = data["X"] + P + Z[i:] + H[:ell]
    data["B"] = data["Y"] + Q + ZA + Z[i+j:] + H[ell:]
    data["U"] = J + (plus(L, R) if s else plus(L+ZB, R+ZA))
    data["V"] = XP + YQ + plus(XH, YH)[s:]
    body = Z + L + R + J[s:]
    prefix = [ZA[0] ^ ZB[0] ^ J[0]] if s else []
    pad = len(data["K"]) - len(body)
    require(pad == int(which == "C"), "padding")
    data["W"] = prefix + plus(data["K"], body + [0]*pad)
    for f, allowed in INPUT.items():
        require(len(data[f]) == n * CHANNEL[f], ("channel length", f))
        mask = sum(collect(data, allowed))
        require(all((row & ~mask) == 0 for row in data[f]), ("unavailable input", f))
    for sink, (obs, demand) in RECEIVERS.items():
        got, need = collect(data, obs), collect(data, demand)
        require(rank(got) == rank(got + need), (which, sink, "undecodable"))
        # Negative control. No single indispensable bit of the sole W path
        # may vanish unnoticed at L_A when the entire key fills W.
        if sink == "L_A" and s == 0:
            for k in range(len(data["W"])):
                cut = data["W"][:k]+data["W"][k+1:]+collect(data, "AU")
                require(rank(cut) < rank(cut+need), "missing W bit not detected")
    if which == "K":
        require(Fraction(sum(lengths.values()), n) == Fraction(215, 3), which)
    print("Rank OK ", which, "block", n, tuple(lengths.values()), "all seven demands")


def field_table(degree, poly):
    size = 1 << degree

    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a >= size:
                a ^= poly
        return v

    tab = [[mul(a, b) for b in range(size)] for a in range(size)]
    for a in range(1, size):
        require(sorted(tab[a]) == list(range(size)), "field division")
    for a, b, c in product(range(size), repeat=3):
        require(tab[a][b] == tab[b][a], "field commutativity")
        require(tab[a][tab[b][c]] == tab[tab[a][b]][c], "field associativity")
        require(tab[a][b ^ c] == tab[a][b] ^ tab[a][c], "field distributivity")
    return tab


def field_code():
    F = range(8)
    mul = field_table(3, 0b1011)
    div = [[0]*8 for _ in F]
    for x in range(1, 8):
        for y in F:
            div[mul[x][y]][x] = y
    pairs = [(x, y) for x in F for y in F if x <= y]
    require(len(pairs) == 36 and len(pairs)**4 <= 2**21, "unordered pair capacity")
    require(35*(1 + 36 + 36**2 + 36**3) == 36**4-1, "base 36")
    seen = {}
    fibers = {}
    for a, b, x, y in product(F, repeat=4):
        left, right = mul[a][x] ^ b, mul[a][y] ^ b
        key = (x, left, y, right)
        seen.setdefault(key, set()).add((a, b))
        if x != y:
            slope = div[left ^ right][x ^ y]
            require((slope, left ^ mul[slope][x]) == (a, b), "line recovery")
        d, e = a ^ x ^ y, b ^ mul[x][y]
        fibers.setdefault((d, e), {}).setdefault((a, b), set()).add((x, y))
        index = pairs.index(tuple(sorted((x, y))))
        r, t = pairs[index]
        for k1, k2 in product(F, repeat=2):
            w1, w2 = d ^ k1, e ^ k2
            read_d, read_e = w1 ^ k1, w2 ^ k2
            require((read_d ^ a ^ y, read_d ^ a ^ x) == (x, y), "T_X, T_Y")
            require((read_d ^ x ^ y, read_e ^ mul[x][y]) == (a, b), "T_C")
            for point, value in ((x, left), (y, right)):
                deduced = value ^ mul[point][point] ^ mul[d][point]
                require((w1 ^ d, w2 ^ deduced) == (k1, k2), "L_A or L_B")
            require((w1 ^ a ^ r ^ t, w2 ^ b ^ mul[r][t]) == (k1, k2), "L_C")
    require(len(fibers) == 64, "quadratic fibers")
    for (x, _, y, _), options in seen.items():
        require(len(options) == (8 if x == y else 1), "slope ambiguity")
    # Without the slope bits the rectangle bound actually fails. Each
    # fixed D gives 8 singleton matchings and 28 doubleton matchings.
    for part in fibers.values():
        require(sorted(map(len, part.values())) == [1]*8+[2]*28, "fiber profile")
        area = sum(len(block)**2 for block in part.values())
        left, right = set(), set()
        for (a, b), block in part.items():
            left.update((x, mul[a][x] ^ b) for x, y in block)
            right.update((y, mul[a][y] ^ b) for x, y in block)
        require(area == 120 > len(left)*len(right) == 64, "rectangle control")
    print("Field OK 262144 scalar tuples including keys, 36^4 pairs fit, 120 > 64 control")


def erasure_checks():
    # Keep the formal proof constant as a second control.
    rho = Fraction(17, 16)**12 * Fraction(4, 9)
    require(rho**9 < Fraction(1, 2), rho)
    rho = Fraction(21, 20)**12 * Fraction(25, 49)
    require(rho**8 < Fraction(1, 2), rho)
    require(2**9 > 12*27 and min(SOURCE["X"], CHANNEL["A"], CHANNEL["W"]) >= 9,
            "coordination overhead")
    for n in (1, 2, 3, 4, 8, 12, 27, 54, 108, 216):
        total = 0
        m = 4*n
        for e in range(m+1):
            multiplicity = comb(m, e)*7**(m-e)
            scaled = Fraction(min(1 << (3*e), 1 << (2*n)), 1 << (2*n))
            require(scaled**3 <= Fraction(7, 5)**(3*e-2*n), (n, e))
            total += multiplicity * scaled
        q = (2*n)//3
        forced = comb(m, q+1)*7**(m-q-1)
        require(forced <= total <= 10*forced, "binomial tail comparison")
        for j in range(m):
            ratio = Fraction(m-j, 7*(j+1))
            if j < q:
                require(1/(8*ratio) <= Fraction(7, 40), "lower-tail ratio")
            if j > q:
                require(ratio <= Fraction(5, 7), "upper-tail ratio")
        require((total / 8**m)**3 <= rho**n, ("moment sum", n))
    # Compare with the exact mean failure probability, exposing columns
    # successively. After 2n independent columns the next must be dependent.
    for n in (1, 2, 3, 7, 12, 27, 53):
        den, q = 1 << (2*n), (2*n)//3
        full, mean = Fraction(1), Fraction(0)
        for j in range(1, 4*n+1):
            for i in range(3*j-3, min(3*j, 2*n+1)):
                full *= Fraction(den - (1 << i), den)
            mean += comb(4*n, j)*7**(4*n-j)*(1-full)
        forced = comb(4*n, q+1)*7**(4*n-q-1)
        require(forced <= mean < 10*forced, ("rank comparison", n))
        require((mean / 8**(4*n))**24 < Fraction(1, 2**n), ("rank exponent", n))
    # An explicit finite n=4 syndrome, independent of the existence proof.
    # View each three-bit input as a vector in a three-dimensional subspace
    # of GF(16). Record its ordinary and position-weighted sums.
    F16 = field_table(4, 0b10011)
    cols = [[b | (F16[i][b] << 4) for b in (1, 2, 4)] for i in range(16)]
    bad = 0
    for mask in range(1 << 16):
        v = [c for i in range(16) if (mask >> i) & 1 for c in cols[i]]
        fail = rank(v) < len(v)
        require(fail == (len(v) > 6), ("erased submatrix", mask))
        if fail:
            bad += 7**(16-len(v)//3)
    require(bad == 8**16 - sum(comb(16, j)*7**(16-j) for j in range(3)),
            "finite erasure weight")
    # Exhibit an ambiguous pair when X=Y=0. The first three slopes vary.
    images = {}
    for word in range(512):
        syndrome = 0
        for bit in range(9):
            if word >> bit & 1:
                syndrome ^= cols[bit//3][bit % 3]
        if syndrome in images:
            require(images[syndrome] != word, "negative control")
            break
        images[syndrome] = word
    else:
        raise AssertionError("missing collision")
    print("Erasures OK 65536 masks, ambiguity detected, exact moment and 9-bit bounds")


def helper_checks():
    # At n=1 a zero matrix suffices on the empty erasure set. At most four
    # shifts are excluded, so a list of five constants covers all differences.
    for z in product(range(8), repeat=4):
        shift = next(a for a in range(5) if a not in z)
        shifted = tuple(x ^ shift for x in z)
        require(0 not in shifted, ("shift leaves an erasure", z))
        require(tuple(x ^ shift for x in shifted) == z, "translation inverse")
    # Check the 24-choice union bound at sample lengths. For one shift
    # with j zero positions the numerator for three matrices is u(j)^3
    # over (2^(2n))^3, where u(j) = min(2^(2n), 2^(3j)-1).
    # dp[t] sums products of these numerators over length-t difference
    # words using a growing alphabet. Choose the j positions of each
    # new symbol. Every symbol corresponds to exactly one shift.
    require(16 < 8 * 3 <= 32, "index size for 24 choices")
    for n in (1, 2, 3, 4, 8):
        m, denom = 4*n, 1 << (2*n)
        terms = [min(denom, (1 << (3*j))-1)**3 for j in range(m+1)]
        dp = [1] + [0]*m
        for _ in range(8):
            dp = [sum(comb(t, j)*terms[j]*dp[t-j] for j in range(t+1))
                  for t in range(m+1)]
        require(dp[m] < denom**24, ("indexed syndrome bound", n))
    print("Shifts OK 4096 one-use differences, five-bit union bound at sample lengths")


def mixed_helper():
    """Finite checks of the arithmetic, pair schedule and witness bounds."""
    require(36**4 * 136**3 < 2**42 and 36**4 < 2**21, "mixed pair packing")
    failure = sum(Fraction(comb(15, s), 2**(10*(s-1))) for s in range(2, 16))
    require(failure < Fraction(1, 2), "dependent witness sum")
    # In the 15 matchings of a cycle each pair of labels occurs once.
    edges = set()
    for v in range(1, 16):
        pairs = {(j, j ^ v) for j in range(16) if j < (j ^ v)}
        require(len(pairs) == 8 and not edges.intersection(pairs), "matching")
        require({j for pair in pairs for j in pair} == set(range(16)), "partition")
        kept = [set(pair)-{0} for pair in pairs]
        require(sorted(map(len, kept)) == [1]+[2]*7
                and set.union(*kept) == set(range(1, 16)), "fifteen active shifts")
        edges.update(pairs)
    require(len(edges) == comb(16, 2), "all shift pairs")
    # Rounding, bit budgets and the two types of union bound.
    for n in range(1, 121):
        k, p = divmod(n, 2)
        m, large, h = 4*k + 4*p, 3*k, 2*n + 22
        require(3*m + 4*large == 12*n and 42*k + 21*p == 21*n, "mixed lengths")
        require(24*n+h+4 == 26*(n+1) and 12*n+4 <= 12*(n+1)
                and 24*n+4 <= 24*(n+1), "shift and syndrome budgets")
        require(12*n+6*m+4*large-15*h <= -324, "independent witnesses")
        require((12*n//5 > h) == (n >= 58), "five-group threshold")
        if n >= 58:
            q, r = divmod(12*n, 5)
            goals = [q + int(i < r) for i in range(5)]
            groups = [d % 3 for d in goals]
            triples, residue = divmod(large-sum(groups), 3)
            require(residue == 0 and triples >= 0, "initial large coordinates")
            for i, d in enumerate(goals):
                take = min(triples, (d-4*groups[i])//12)
                triples -= take
                groups[i] += 3*take
            small = [(d-4*b)//3 for d, b in zip(goals, groups)]
            require(triples == 0 and sum(groups) == large and min(small) >= 0
                    and sum(small) == m and all(3*a+4*b == d > h
                    for a, b, d in zip(small, groups, goals)), "five-label obstruction")
        for s in range(2, 16):
            cost = 3*comb(s, 2)*((m+14)//15) if s <= 7 else 6*m
            require(cost <= (s-1)*(h-10), ("minimal relation", n, s))
    # Check interpolation and the three reconstructions of the quadratic
    # in the larger field. The two mask translations are additive inverses.
    mul = field_table(4, 0b10011)
    for a, b, x, y in product(range(16), repeat=4):
        d, e = a ^ x ^ y, b ^ mul[x][y]
        left, right = mul[a][x] ^ b, mul[a][y] ^ b
        if x != y:
            require(mul[x ^ y].index(left ^ right) == a, "large slope")
        for z, value in ((x, left), (y, right)):
            require(value ^ mul[z][z] ^ mul[d][z] == e, "large point")
        u, v = sorted((x, y))
        require((a ^ u ^ v, b ^ mul[u][v]) == (d, e), "large unordered pair")
        require((d ^ a ^ y, d ^ a ^ x, d ^ x ^ y, e ^ mul[x][y]) ==
                (x, y, a, b), "large missing message")
    print("Mixed fields OK   pairings, budgets, rank bounds and GF(16) identities")


def augmented_region():
    """Sample the tradeoff, including the two changes of distance formula."""
    for delta in [Fraction(1, 100), Fraction(1, 9), Fraction(1, 5),
                  Fraction(9), Fraction(12), Fraction(13)]:
        t = min(delta, Fraction(12))
        a = max(t, Fraction(1, 9))
        for u in [0, t/2, t]:
            point = dict(C=24, X=12-u, Y=12+u, K=24)
            clipped = {s: max(0, x-a) for s, x in point.items()}
            require(weight(point) == 168 and sum(point.values()) == 72, "segment")
            require(all(0 <= x <= SOURCE[s] for s, x in clipped.items())
                    and weight(clipped) <= 167, "distance upper bound")
            if 0 < u < 12:
                # Only check integral budgets at lengths with both payloads.
                for N in (12000, 12001):
                    m = (u*N-5)//12
                    if 1 <= m <= N-2:
                        require(12*m+5 <= delta*N and 0 <= u*N-5-12*m < 12,
                                "joint helper budget")
    print("Augmented region OK   sample budgets and distances")


def valid_decoder(pairs):
    seen = {}
    for obs, want in pairs:
        if seen.setdefault(obs, want) != want:
            return False
    return True


def binary_sweep():
    # One bit per message, A and B up to four letters, U,V,W up to two.
    # Normalize A,B independently by renaming symbols in order of first use.
    triples = list(product(range(2), repeat=3))
    maps = [f for f in product(range(4), repeat=4)
            if all(v <= 1+max(f[:i], default=-1) for i, v in enumerate(f))]
    ab = [(a, b) for a, b in product(maps, repeat=2)
          if len({(a[2*c+x], b[2*c+y]) for c, x, y in triples}) == 8]
    require(len(ab) == 13, "T filter")
    bijective_slices = []
    for f in product(range(2), repeat=8):
        if all(len({(f[j],) + r[:i] + r[i+1:] for j, r in enumerate(triples)}) == 8
               for i in range(3)):
            bijective_slices.append(f)
    require(len(bijective_slices) == 2, "W filter")
    checked = tight = feasible = 0
    for a, b in ab:
        av = [a[2*c+x] for c, x, y in triples]
        bv = [b[2*c+y] for c, x, y in triples]
        cv = [c for c, x, y in triples]
        # All nonempty subsets that can be one W fiber for a fixed K,
        # including slices of W maps with larger alphabets.
        for mask in range(1, 256):
            cells = [l for l in range(8) if mask >> l & 1]
            if any(len({triples[l][:i]+triples[l][i+1:] for l in cells}) < len(cells)
                   for i in range(3)):
                continue
            sizes = [len({f[l] for l in cells}) for f in (av, bv, cv)]
            area = sum(sum(cv[l] == c for l in cells)**2 for c in range(2))
            require(area <= sizes[0]*sizes[1], ("disjoint products", mask))
            require(len(cells)**3 <= 4*sizes[0]*sizes[1]*sizes[2], "fiber bound")
        for w in product(bijective_slices, repeat=2):
            # At fixed A,B,W the two U tests and the V test are independent
            # constraints. Enumerating their Cartesian product loses no maps.
            domain = list(product(range(2), range(8)))
            us = [u for u in product(range(2), repeat=8)
                  if all(valid_decoder(((w[k][l], f[l], u[l]), k)
                                       for k, l in domain) for f in (av, bv))]
            vs = [v for v in product(range(2), repeat=4)
                  if valid_decoder(((w[k][l], cv[l], v[l % 4]), k)
                                   for k, l in domain)]
            checked += 256*16
            for u, v in product(us, vs):
                feasible += 1
                for val in range(2):
                    used = [[{f[l] for l in range(8) if w[k][l] == val}
                             for k in range(2)] for f in (av, bv, cv)]
                    for f, side, sets in zip((av, bv, cv), (u, u, v), used):
                        require(sum(map(len, sets)) <= len(set(f))*len(set(side)),
                                "K packing")
                rhs = (len(set(w[0]+w[1]))**3*len(set(a))*len(set(b))
                       *len(set(u))**2*len(set(v)))
                require(2**9 <= rhs, ("product inequality", a, b, u, v, w))
                tight += int(rhs == 2**9)
    require((checked, feasible, tight) == (212992, 112, 32), "binary control")
    print("Binary sweep OK", checked, "after T filters,", feasible, "feasible,", tight, "tight")


if __name__ == "__main__":
    check_tables()
    topology()
    for name, row in ROWS.items():
        boundary(name, row)
    field_code()
    erasure_checks()
    helper_checks()
    mixed_helper()
    augmented_region()
    binary_sweep()
    print("PASS")

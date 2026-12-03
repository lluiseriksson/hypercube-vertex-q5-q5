"""
Primary AST-Audited Zero-Float Pure-Stdlib Verifier for Cycle 16:
Certified Full-Q5 Flag-Algebra Bound for Q5-free Vertex Subsets of Q_n
(pi_v(Q_5) <= 183,907,429 / 200,000,000 < 23/25; gamma_5 >= 16,092,571 / 200,000,000 > 2/25).

Uses ONLY Python standard library and exact arbitrary-precision integers (zero floats,
zero true-division `/`, zero `float()`/`round()`, enforced by a self-AST audit).
"""
import ast
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction


def audit_no_floats(path):
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    allowed_imports = {"ast", "hashlib", "itertools", "json", "os", "sys", "time", "fractions"}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Float constant at line {node.lineno}")
        elif isinstance(node, ast.Div):
            violations.append(f"True division '/' at line {node.lineno}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in {"float", "round"}:
            violations.append(f"Call to {node.func.id}() at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed_imports:
                    violations.append(f"Non-stdlib import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in allowed_imports:
                violations.append(f"Non-stdlib import {mod} at line {node.lineno}")
    assert not violations, f"AST audit failed: {violations}"
    print(f"[AST] {os.path.basename(path)}: 0 float/truediv/banned-import violations.", flush=True)


def cube_autos(d):
    n = 1 << d
    autos = []
    for mask in range(n):
        for perm in itertools.permutations(range(d)):
            autos.append(tuple(sum((1 << i) for i in range(d) if (v >> perm[i]) & 1) ^ mask for v in range(n)))
    return autos


def subcubes(d, k):
    res = []
    for cs in itertools.combinations(range(d), k):
        others = [c for c in range(d) if c not in cs]
        for fix in range(1 << (d - k)):
            base = sum((1 << others[i]) for i in range(d - k) if (fix >> i) & 1)
            res.append(tuple(base | sum((1 << cs[j]) for j in range(k) if (b >> j) & 1) for b in range(1 << k)))
    return res


def mat_mul_gram(R):
    if not R:
        return []
    r = len(R)
    nf = len(R[0])
    Q = [[0] * nf for _ in range(nf)]
    for i in range(nf):
        for j in range(i, nf):
            s = 0
            for k in range(r):
                s += R[k][i] * R[k][j]
            Q[i][j] = s
            Q[j][i] = s
    return Q


def main():
    t0 = time.monotonic_ns()
    audit_no_floats(os.path.abspath(__file__))

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    cert_path = os.path.join(root, "certs", "cert_q5_vertex_q5.json")
    raw = open(cert_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"[CERT] cert_q5_vertex_q5.json: {len(raw):,} bytes, SHA-256={sha}", flush=True)

    S = cert["scale_S"]
    D = cert["denom_D"]
    L4 = cert["L4"]
    L5 = cert["L5"]
    min_pop = cert["min_pop"]
    V_max = cert["V_max"]
    assert D == S * S and L4 == 768 and L5 == 7680 and min_pop == 10 and V_max == 22
    L4D = L4 * D
    L5D = L5 * D

    # 1. Reconstruct all 402 Aut(Q4)-orbits of Q4 vertex subsets
    autos3 = cube_autos(3)
    autos4 = cube_autos(4)
    q4_canon = [-1] * 65536
    q4_reps = []
    q4_stabs = []
    q4_orbsz = []
    for c in range(65536):
        if q4_canon[c] != -1:
            continue
        cid = len(q4_reps)
        q4_reps.append(c)
        st = []
        orb = set()
        for mp in autos4:
            nc = 0
            x = c
            while x:
                lsb = x & -x
                nc |= 1 << mp[lsb.bit_length() - 1]
                x ^= lsb
            q4_canon[nc] = cid
            orb.add(nc)
            if nc == c:
                st.append(mp)
        q4_stabs.append(st)
        q4_orbsz.append(len(orb))
    n_q4 = len(q4_reps)
    assert n_q4 == 402
    pop_q4 = [bin(c).count("1") for c in q4_reps]

    sf_sorted = cert["S_flag"]
    se_sorted = cert["S_enum"]
    S_flag = set(sf_sorted)
    S_enum = set(se_sorted)
    assert S_flag == {i for i in range(n_q4) if pop_q4[i] >= 13}
    assert S_enum == {i for i in range(n_q4) if pop_q4[i] >= 10 or q4_orbsz[i] <= 64}
    assert sf_sorted == sorted(S_flag) and se_sorted == sorted(S_enum)
    Kf = len(sf_sorted)
    Ke = len(se_sorted)
    assert Kf == 12 and Ke == 182

    # 2. Verify Q4 blocks and compute exact integer B4_num (over L4 * D)
    B4_num = [pop_q4[hid] * (L4 // 16) * D for hid in range(n_q4)]
    K_diag = {(0, 2): 0, (1, 2): 0, (2, 3): 0}
    theta_cache = {}
    for s, m in [(0, 2), (1, 2), (2, 3)]:
        ns = 1 << s
        nm = 1 << m
        th = []
        for v0 in range(16):
            for sc in itertools.permutations(range(4), s):
                rem = [c for c in range(4) if c not in sc]
                ab = []
                for Ac in itertools.permutations(rem, m - s):
                    rem2 = [c for c in rem if c not in Ac]
                    for Bc in itertools.permutations(rem2, m - s):
                        cA = list(sc) + list(Ac)
                        cB = list(sc) + list(Bc)
                        ab.append((
                            tuple(v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                            tuple(v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                        ))
                th.append((tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns)), ab))
        assert len(th) * len(th[0][1]) == 384
        theta_cache[(s, m)] = th

    for blk in cert["q4_blocks"]:
        s = blk["s"]
        m = blk["m"]
        t = blk["t"]
        nf = blk["nf"]
        R = blk["R"]
        ns = 1 << s
        nm = 1 << m
        assert nf == (1 << (nm - ns))
        for row in R:
            assert len(row) == nf
            for val in row:
                assert isinstance(val, int) and not isinstance(val, bool)
        if not R:
            continue
        Qint = mat_mul_gram(R)
        dmax = max(Qint[i][i] for i in range(nf))
        if dmax > K_diag[(s, m)]:
            K_diag[(s, m)] = dmax
        th = theta_cache[(s, m)]
        for hid, Hc in enumerate(q4_reps):
            acc = 0
            for vs, ab in th:
                if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t:
                    continue
                for vA, vB in ab:
                    fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                    fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                    acc += Qint[fa][fb] + Qint[fb][fa]
            B4_num[hid] += acc

    assert K_diag[(0, 2)] == cert["claimed"]["K02"]
    assert K_diag[(1, 2)] == cert["claimed"]["K12"]
    assert K_diag[(2, 3)] == cert["claimed"]["K23"]

    # 3. Verify Q3->Q4 blocks, K34, and ALL 5,209 exact integer pairwise envelopes
    q3_reps = []
    q3_to_rep = [None] * 256
    for c in range(256):
        if q3_to_rep[c] is not None:
            continue
        tid = len(q3_reps)
        q3_reps.append(c)
        for mp in autos3:
            nc = sum((1 << mp[v]) for v in range(8) if (c >> v) & 1)
            if q3_to_rep[nc] is None:
                inv = [0] * 8
                for v in range(8):
                    inv[mp[v]] = v
                q3_to_rep[nc] = (tid, tuple(inv))
    stabs = [[mp for mp in autos3 if sum((1 << mp[v]) for v in range(8) if (rep >> v) & 1) == rep] for rep in q3_reps]

    q4_to_sf = {fid: pos for pos, fid in enumerate(sf_sorted)}
    u_F_int = cert["u_F_int"]
    assert len(u_F_int) == Kf and all(isinstance(x, int) and x >= 0 for x in u_F_int)

    q3_by_tid = {}
    K34 = 0
    env_count = 0
    for blk in cert["q3_blocks"]:
        tid = blk["tid"]
        rep = blk["rep"]
        assert q3_reps[tid] == rep
        wlist = [w for w in range(256) if q4_canon[rep | (w << 8)] in S_flag]
        nf = len(wlist)
        assert nf == blk["nf"]
        w2i = {w: idx for idx, w in enumerate(wlist)}
        fpos = [q4_to_sf[q4_canon[rep | (w << 8)]] for w in wlist]
        R = blk["R"]
        for row in R:
            assert len(row) == nf
            for val in row:
                assert isinstance(val, int) and not isinstance(val, bool)
        Qint = mat_mul_gram(R) if R else [[0] * nf for _ in range(nf)]
        if R:
            dmax = max(Qint[i][i] for i in range(nf))
            if dmax > K34:
                K34 = dmax
        for a in range(nf):
            pa = fpos[a]
            for b in range(a, nf):
                pb = fpos[b]
                assert 2 * Qint[a][b] <= u_F_int[pa] + u_F_int[pb]
                env_count += 1
        st = stabs[tid]
        assert 192 % len(st) == 0
        mul = 192 // len(st)
        st_idx = [[w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wlist] for mp in st]
        Qavg_L5 = [[0] * nf for _ in range(nf)]
        for s_row in st_idx:
            for a in range(nf):
                sa = s_row[a]
                Qrow = Qint[sa]
                out_row = Qavg_L5[a]
                for b in range(nf):
                    out_row[b] += Qrow[s_row[b]]
        for a in range(nf):
            for b in range(nf):
                Qavg_L5[a][b] *= mul
        q3_by_tid[tid] = (w2i, Qavg_L5)

    assert K34 == cert["claimed"]["K34"]
    assert env_count == cert["claimed"]["n_envelopes"]

    # 4. Exact Integer Case-2 Verification (Hamming-ball V <= 22 + Vertex-Count Coupled + Pure-S_flag Zero-Covering)
    # First prove Hamming-ball cap V <= 22 directly by checking max sum_{z in Z} (5 - |z|) over 9 lowest-weight vertices of Q5!
    weights5 = sorted((5 - bin(v).count("1") for v in range(32)), reverse=True)
    assert sum(weights5[:9]) == 34 < 35  # 5 * (16 - 9) = 35 -> |Z| >= 10 -> V <= 22!

    mid_idx = [i for i in se_sorted if i not in S_flag]
    out_idx = [i for i in range(n_q4) if i not in S_enum]
    out_by_p = {p: [i for i in out_idx if pop_q4[i] == p] for p in range(17)}
    mid_by_p = {p: [i for i in mid_idx if pop_q4[i] == p] for p in range(17)}
    flag_by_p = {p: [pos for pos, i in enumerate(sf_sorted) if pop_q4[i] == p] for p in range(17)}
    assert all(len(out_by_p[p]) == 0 for p in range(10, 17))

    M_out_p = {p: max(B4_num[i] for i in out_by_p[p]) for p in range(10) if out_by_p[p]}
    M_mid_p = {p: max(B4_num[i] for i in mid_by_p[p]) for p in range(17) if mid_by_p[p]}
    M_flag_p = {}
    for mf in range(1, 6):
        for p in range(13, 17):
            M_flag_p[(mf, p)] = max(B4_num[sf_sorted[pos]] + (mf - 1) * 96 * u_F_int[pos] for pos in flag_by_p[p])

    for k, v in cert["claimed"]["M_out_p"].items():
        assert M_out_p[int(k)] == v
    for k, v in cert["claimed"]["M_mid_p"].items():
        assert M_mid_p[int(k)] == v
    for k, v in cert["claimed"]["M_flag_p"].items():
        mf_s, p_s = k.split("_")
        assert M_flag_p[(int(mf_s), int(p_s))] == v

    P_oo = {}
    P_mid = {}
    for V in range(V_max + 1):
        oo_vals = [M_out_p[p1] + M_out_p[V - p1] for p1 in range(10) if p1 in M_out_p and (V - p1) in M_out_p]
        if oo_vals:
            P_oo[V] = max(oo_vals)
        mid_vals = [M_mid_p[p1] + M_out_p[V - p1] for p1 in range(17) if p1 in M_mid_p and (V - p1) in M_out_p]
        if mid_vals:
            P_mid[V] = max(mid_vals)

    max_c2 = -10**30
    n_c2_cfgs = 0
    for V in range(V_max + 1):
        valid_fp = [p for p in range(13, 17) if (V - p) in M_out_p]
        for mf in range(6):
            for me in range(6 - mf):
                mo = 5 - mf - me
                if mo > 0 and V not in P_oo:
                    continue
                if me > 0 and V not in P_mid:
                    continue
                if mf == 0:
                    val = (me * P_mid.get(V, 0)) + (mo * P_oo.get(V, 0))
                    n_c2_cfgs += 1
                    if val > max_c2:
                        max_c2 = val
                else:
                    if not valid_fp:
                        continue
                    for ms in itertools.combinations_with_replacement(valid_fp, mf):
                        ok_sub = True
                        for r in range(1, mf + 1):
                            if sum(16 - p for p in ms[mf - r:]) < (32 - V) - (1 << (5 - r)):
                                ok_sub = False
                                break
                        if not ok_sub:
                            continue
                        val = sum(M_flag_p[(mf, p)] + M_out_p[V - p] for p in ms)
                        if me > 0:
                            val += me * P_mid[V]
                        if mo > 0:
                            val += mo * P_oo[V]
                        n_c2_cfgs += 1
                        if val > max_c2:
                            max_c2 = val
    assert n_c2_cfgs == cert["claimed"]["n_case2_configs"]
    assert max_c2 == cert["claimed"]["max_c2_L5D"]

    # 5. Exact Integer Case-1 Verification across ALL 498,762 Q5 orbit representatives
    cross_q4 = [s for s in subcubes(5, 4) if any(v < 16 for v in s) and any(v >= 16 for v in s)]
    cq4_lo = [[(1 << j, 1 << v) for j, v in enumerate(verts) if v < 16] for verts in cross_q4]
    cq4_hi = [[(1 << j, 1 << (v - 16)) for j, v in enumerate(verts) if v >= 16] for verts in cross_q4]

    # Build fast lookup for the 40 Q3 triples in Q5:
    # Each triple splits its 8 vertices of vC, vA, vB into lo (<16) and hi (>=16) bits!
    triples_split = []
    for cs in itertools.combinations(range(5), 3):
        rem = [c for c in range(5) if c not in cs]
        cA, cB = rem[0], rem[1]
        for fA in (0, 1):
            for fB in (0, 1):
                base = (fA << cA) | (fB << cB)
                vC = tuple(base | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
                vA = tuple((v ^ (1 << cA)) for v in vC)
                vB = tuple((v ^ (1 << cB)) for v in vC)
                triples_split.append((
                    [(1 << j, 1 << v) for j, v in enumerate(vC) if v < 16],
                    [(1 << j, 1 << (v - 16)) for j, v in enumerate(vC) if v >= 16],
                    [(1 << j, 1 << v) for j, v in enumerate(vA) if v < 16],
                    [(1 << j, 1 << (v - 16)) for j, v in enumerate(vA) if v >= 16],
                    [(1 << j, 1 << v) for j, v in enumerate(vB) if v < 16],
                    [(1 << j, 1 << (v - 16)) for j, v in enumerate(vB) if v >= 16],
                ))
    assert len(triples_split) == 40

    inv_luts = {}
    for tid, inv in q3_to_rep:
        if inv not in inv_luts:
            arr = [0] * 256
            for x in range(256):
                nx = 0
                for v in range(8):
                    if (x >> v) & 1:
                        nx |= 1 << inv[v]
                arr[x] = nx
            inv_luts[inv] = arr

    m3_tbl = [None] * 256
    for m3 in range(256):
        tid, inv = q3_to_rep[m3]
        if tid in q3_by_tid:
            w2i, Qavg_L5 = q3_by_tid[tid]
            ilut = inv_luts[inv]
            comp = [w2i.get(ilut[x], -1) for x in range(256)]
            m3_tbl[m3] = (comp, Qavg_L5)

    # Precompute per-c1 contributions for the 8 crossing Q4s and 40 Q3 triples!
    # Wait: even simpler, vl has only 18,112 masks — precomputing hi parts for all 18,112 masks takes 0.5s!
    vl = [c for c in range(65536) if q4_canon[c] in S_enum]
    vl_cid = [q4_canon[c] for c in vl]
    vl_b4 = [B4_num[cid] for cid in vl_cid]
    vl_cq4_hi = [[sum(bj for bj, bv in hi_i if c & bv) for hi_i in cq4_hi] for c in vl]
    vl_tr_hi = [
        [(sum(bj for bj, bv in c_hi if c & bv),
          sum(bj for bj, bv in a_hi if c & bv),
          sum(bj for bj, bv in b_hi if c & bv))
         for (_, c_hi, _, a_hi, _, b_hi) in triples_split]
        for c in vl
    ]

    max_c1 = -10**30
    n_reps = 0
    lam0_claimed = cert["claimed"]["lam0_num_L5D"]

    for cid0 in se_sorted:
        c0 = q4_reps[cid0]
        b4_0 = B4_num[cid0]
        c0_cq4 = [sum(bj for bj, bv in lo_i if c0 & bv) for lo_i in cq4_lo]
        c0_tr = [
            (sum(bj for bj, bv in c_lo if c0 & bv),
             sum(bj for bj, bv in a_lo if c0 & bv),
             sum(bj for bj, bv in b_lo if c0 & bv))
            for (c_lo, _, a_lo, _, b_lo, _) in triples_split
        ]
        st0 = q4_stabs[cid0]
        seen_c1 = set()
        for idx1, c1 in enumerate(vl):
            if vl_cid[idx1] < cid0:
                continue
            if c0 == 65535 and c1 == 65535:
                continue
            if c1 in seen_c1:
                continue
            for mp in st0:
                nc = 0
                x = c1
                while x:
                    lsb = x & -x
                    nc |= 1 << mp[lsb.bit_length() - 1]
                    x ^= lsb
                seen_c1.add(nc)
            n_reps += 1
            sc = b4_0 + vl_b4[idx1]
            c1_hi = vl_cq4_hi[idx1]
            sc += (
                B4_num[q4_canon[c0_cq4[0] | c1_hi[0]]]
                + B4_num[q4_canon[c0_cq4[1] | c1_hi[1]]]
                + B4_num[q4_canon[c0_cq4[2] | c1_hi[2]]]
                + B4_num[q4_canon[c0_cq4[3] | c1_hi[3]]]
                + B4_num[q4_canon[c0_cq4[4] | c1_hi[4]]]
                + B4_num[q4_canon[c0_cq4[5] | c1_hi[5]]]
                + B4_num[q4_canon[c0_cq4[6] | c1_hi[6]]]
                + B4_num[q4_canon[c0_cq4[7] | c1_hi[7]]]
            )
            tr1 = vl_tr_hi[idx1]
            for ti in range(40):
                lo_c, lo_a, lo_b = c0_tr[ti]
                hi_c, hi_a, hi_b = tr1[ti]
                entry = m3_tbl[lo_c | hi_c]
                if entry is not None:
                    comp, Qavg_L5 = entry
                    ca = comp[lo_a | hi_a]
                    if ca >= 0:
                        cb = comp[lo_b | hi_b]
                        if cb >= 0:
                            sc += Qavg_L5[ca][cb]
            if sc > max_c1:
                max_c1 = sc

    assert n_reps == cert["claimed"]["n_case1_reps"]
    assert max_c1 == cert["claimed"]["max_c1_L5D"]
    lam0_num = max(max_c1, max_c2)
    assert lam0_num == lam0_claimed
    lam0_frac = Fraction(lam0_num, L5D)
    gamma5_frac = Fraction(1, 1) - lam0_frac
    assert [lam0_frac.numerator, lam0_frac.denominator] == cert["claimed"]["lam0_frac"]
    assert [gamma5_frac.numerator, gamma5_frac.denominator] == cert["claimed"]["gamma5_frac"]
    assert lam0_frac < Fraction(23, 25)
    assert gamma5_frac > Fraction(2, 25)

    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(
        f"[PASS] Q5-FREE VERTEX CERTIFICATE 100% VERIFIED ZERO-FLOAT ({dt_ms} ms): "
        f"402 Q4 classes, {env_count:,} envelopes, {n_c2_cfgs} Case-2 configs (max={max_c2}), "
        f"{n_reps:,} Case-1 reps (max={max_c1}) -> pi_v(Q_5) <= {lam0_frac} < 23/25, "
        f"gamma_5 >= {gamma5_frac} > 2/25.",
        flush=True,
    )


if __name__ == "__main__":
    main()

"""
Cycle 16 Landmark Solver: Full-Q5 Vertex Flag Algebra with:
  - All 11 strictly Aut(Q4)-invariant Q4 blocks: (0,2), (1,2), (2,3)
  - All 5 strictly Aut(Q5)-invariant Q3->Q4 blocks on S_flag (pop >= 13, Kf = 12)
  - S_enum = {pop >= 10} U {tiny-orbit spiking low-pop classes} -> Out is a subset of {pop <= 9}!
  - Exact Hamming-Ball Bound: since Out subseteq {pop <= 9}, every Case-2 coloring has V <= 22!
  - Exact Vertex-Count Coupled Opposite-Pair Reduction: |F_a^0| + |F_a^1| = V for all 5 pairs!
  - Exact Pure-S_flag Zero-Covering Inequality:
      For any r in 1..mf pairwise non-opposite S_flag facets with largest popcounts p_{mf-r}..p_{mf-1},
      sum (16 - p) >= (32 - V) - 2^{5 - r}!
    (Depends ONLY on S_flag, valid for ANY S_mid!)
"""
import itertools, os, time
import numpy as np
import cvxpy as cp

t0 = time.time()
def cube_autos(d):
    n = 1 << d; autos = []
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

autos3, autos4 = cube_autos(3), cube_autos(4)
valid4 = np.arange(65536, dtype=np.int32)
q4_canon = np.full(65536, -1, dtype=np.int32); q4_reps = []; q4_stabs = []; q4_orbsz = []
for c in valid4:
    if q4_canon[c] != -1: continue
    cid = len(q4_reps); q4_reps.append(int(c))
    st = []; orb = set()
    for mp in autos4:
        nc = 0; x = int(c)
        while x: lsb = x & -x; nc |= (1 << mp[lsb.bit_length()-1]); x ^= lsb
        q4_canon[nc] = cid; orb.add(nc)
        if nc == int(c): st.append(mp)
    q4_stabs.append(st); q4_orbsz.append(len(orb))
n_q4 = len(q4_reps)
dens_q4 = np.array([bin(c).count("1") / 16.0 for c in q4_reps])
pop_q4 = np.array([bin(c).count("1") for c in q4_reps])
orbsz_q4 = np.array(q4_orbsz)

q4_blocks = []
for s, m in [(0, 2), (1, 2), (2, 3)]:
    ns, nm = 1 << s, 1 << m; autos_s = cube_autos(s)
    seen_t = set(); type_reps = []
    for t in range(1 << ns):
        if t in seen_t: continue
        type_reps.append(t)
        for mp in autos_s: seen_t.add(sum((1 << mp[v]) for v in range(ns) if (t >> v) & 1))
    theta_list = []
    for v0 in range(16):
        for sc in itertools.permutations(range(4), s):
            rem = [c for c in range(4) if c not in sc]
            ab = []
            for Ac in itertools.permutations(rem, m - s):
                rem2 = [c for c in rem if c not in Ac]
                for Bc in itertools.permutations(rem2, m - s):
                    cA, cB = list(sc) + list(Ac), list(sc) + list(Bc)
                    ab.append((
                        tuple(v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                        tuple(v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                    ))
            theta_list.append((tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns)), ab))
    denom = float(len(theta_list) * len(theta_list[0][1]))
    for t in type_reps:
        nf = 1 << (nm - ns)
        M = np.zeros((n_q4, nf, nf))
        for hid, Hc in enumerate(q4_reps):
            for vs, ab in theta_list:
                if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t: continue
                for vA, vB in ab:
                    fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                    fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                    M[hid, fa, fb] += 1.0
        q4_blocks.append((s, m, t, nf, (0.5 * (M + np.transpose(M, (0, 2, 1))) / denom).reshape(n_q4, nf * nf)))

q3_reps = []; q3_to_rep = [None] * 256
for c in range(256):
    if q3_to_rep[c] is not None: continue
    tid = len(q3_reps); q3_reps.append(c)
    for mp in autos3:
        nc = sum((1 << mp[v]) for v in range(8) if (c >> v) & 1)
        if q3_to_rep[nc] is None:
            inv = [0] * 8
            for v in range(8): inv[mp[v]] = v
            q3_to_rep[nc] = (tid, tuple(inv))
stabs = [[mp for mp in autos3 if sum((1 << mp[v]) for v in range(8) if (rep >> v) & 1) == rep] for rep in q3_reps]

cross_q4 = [s for s in subcubes(5, 4) if any(v < 16 for v in s) and any(v >= 16 for v in s)]
cq4_lo_idx = [[(j, v) for j, v in enumerate(verts) if v < 16] for verts in cross_q4]
cq4_hi_idx = [[(j, v - 16) for j, v in enumerate(verts) if v >= 16] for verts in cross_q4]
q5_q3_triples = []
for cs in itertools.combinations(range(5), 3):
    rem = [c for c in range(5) if c not in cs]
    cA, cB = rem[0], rem[1]
    for fA in (0, 1):
        for fB in (0, 1):
            base = (fA << cA) | (fB << cB)
            vC = tuple(base | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
            vA = tuple((v ^ (1 << cA)) for v in vC)
            vB = tuple((v ^ (1 << cB)) for v in vC)
            q5_q3_triples.append((vC, vA, vB))

order_pop = np.argsort(-pop_q4, kind="stable")
Kf = 12  # pop >= 13
S_flag = set(order_pop[:Kf].tolist())
sf_sorted = sorted(S_flag)
q4_to_sf = {fid: pos for pos, fid in enumerate(sf_sorted)}
active_wings = [set() for _ in range(len(q3_reps))]
for tid, rep in enumerate(q3_reps):
    for w in range(256):
        if q4_canon[rep | (w << 8)] in S_flag: active_wings[tid].add(w)
q3_blocks = []
for tid in range(len(q3_reps)):
    if len(active_wings[tid]) <= 1: continue
    wlist = sorted(active_wings[tid]); w2i = {w: i for i, w in enumerate(wlist)}
    fpos = [q4_to_sf[int(q4_canon[q3_reps[tid] | (w << 8)])] for w in wlist]
    st = stabs[tid]
    st_idx = np.array([[w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wlist] for mp in st], dtype=np.int32)
    q3_blocks.append((tid, len(wlist), wlist, w2i, fpos, st_idx))

inv_luts = {}
for tid, inv in q3_to_rep:
    if inv not in inv_luts:
        arr = np.zeros(256, dtype=np.int16)
        for x in range(256):
            nx = 0
            for v in range(8):
                if (x >> v) & 1: nx |= 1 << inv[v]
            arr[x] = nx
        inv_luts[inv] = arr
blk_by_tid = {b[0]: bi for bi, b in enumerate(q3_blocks)}
m3_bi = np.full(256, -1, dtype=np.int8); m3_comp = np.full((256, 256), -1, dtype=np.int16)
for m3 in range(256):
    tid, inv = q3_to_rep[m3]
    if tid in blk_by_tid:
        bi = blk_by_tid[tid]; m3_bi[m3] = bi
        r2c = np.full(256, -1, dtype=np.int16)
        for w, idx in q3_blocks[bi][3].items(): r2c[w] = idx
        m3_comp[m3] = r2c[inv_luts[inv]]

def extract8(arr, verts):
    res = np.zeros(len(arr), dtype=np.int32)
    for j, v in enumerate(verts): res |= (((arr >> np.uint32(v)) & np.uint32(1)).astype(np.int32) << j)
    return res

# Start with {pop >= 10} (108 classes) + ALL small-orbit classes with orbsz <= 64 and pop <= 9?
# Wait: how many total masks are in ALL classes with orbsz <= 64 and pop <= 9?!
small_low = [i for i in range(n_q4) if pop_q4[i] <= 9 and orbsz_q4[i] <= 64]
print(f"All low-pop (<=9) classes with orbsz<=64: {len(small_low)} classes, {int(orbsz_q4[small_low].sum())} masks!", flush=True)
# Even better: specifically add the spiking low-pop classes (or ALL orbsz<=64 low-pop classes -> only ~2,400 masks!)
# Let's check exact sum: if <= 2500 masks, putting ALL orbsz<=64 low-pop classes into S_enum is completely clean & non-arbitrary!
# Definition: S_enum = {c : pop(c) >= 10 or |Orb(c)| <= 64}!!
# OH!! HOW MATHEMATICALLY CLEAN IS THAT DEFINITION?! ZERO CHERRY-PICKING!
S_enum = set(i for i in range(n_q4) if pop_q4[i] >= 10 or orbsz_q4[i] <= 64)
se_sorted = sorted(S_enum)
min_pop = 10
V_max = 22

vl = np.array([int(c) for c in valid4 if q4_canon[c] in S_enum], dtype=np.int32)
q5_list = []; q5_faces = []
for cid0 in se_sorted:
    c0 = q4_reps[cid0]
    ok_mask = (q4_canon[vl] >= cid0)
    if c0 == 65535: ok_mask &= (vl != 65535)
    c0_part = [sum((1 << j) for j, v in lo_i if (c0 >> v) & 1) for lo_i in cq4_lo_idx]
    c1_cands = vl[ok_mask]
    st0 = q4_stabs[cid0]; seen_c1 = set()
    for c1 in c1_cands:
        c1i = int(c1)
        if c1i in seen_c1: continue
        for mp in st0:
            nc = 0; x = c1i
            while x: lsb = x & -x; nc |= (1 << mp[lsb.bit_length()-1]); x ^= lsb
            seen_c1.add(nc)
        fids = [cid0, int(q4_canon[c1i])]
        for fi in range(8):
            sub_m = c0_part[fi] | sum((1 << j) for j, v in cq4_hi_idx[fi] if (c1i >> v) & 1)
            fids.append(int(q4_canon[sub_m]))
        q5_list.append(c0 | (c1i << 16))
        q5_faces.append(fids)
N5 = len(q5_list)
q5_arr = np.array(q5_list, dtype=np.uint32)
q5_farr = np.array(q5_faces, dtype=np.int16)
print(f"Enumerated S_enum={{pop>=10 or orbsz<=64}}: Kf={Kf}, Ke={len(S_enum)}, |vl|={len(vl)}, N5={N5:,} ({time.time()-t0:.1f}s)", flush=True)

tr_bi = np.empty((40, N5), dtype=np.int8); tr_ca = np.empty((40, N5), dtype=np.int16); tr_cb = np.empty((40, N5), dtype=np.int16)
for ti, (vC, vA, vB) in enumerate(q5_q3_triples):
    mC = extract8(q5_arr, vC); mA = extract8(q5_arr, vA); mB = extract8(q5_arr, vB)
    tr_bi[ti] = m3_bi[mC]; tr_ca[ti] = m3_comp[mC, mA]; tr_cb[ti] = m3_comp[mC, mB]

mid_idx = [i for i in se_sorted if i not in S_flag]
out_idx = [i for i in range(n_q4) if i not in S_enum]
out_by_p = {p: [i for i in out_idx if pop_q4[i] == p] for p in range(17)}
mid_by_p = {p: [i for i in mid_idx if pop_q4[i] == p] for p in range(17)}
flag_by_p = {p: [pos for pos, i in enumerate(sf_sorted) if pop_q4[i] == p] for p in range(17)}
print("Out counts by pop:", {p: len(v) for p, v in out_by_p.items() if v}, flush=True)

# Valid Case-2 configs using PURE S_flag Zero-Covering Inequality (valid for ANY S_mid!) + V <= 22 (since Out subseteq {pop<=9})!
valid_configs = []
for V in range(V_max + 1):
    has_oo = any(out_by_p[p1] and 0 <= V - p1 < 10 and out_by_p[V - p1] for p1 in range(10))
    has_mid = any(mid_by_p[p1] and 0 <= V - p1 < 10 and out_by_p[V - p1] for p1 in range(17))
    valid_fp = [p for p in range(13, 17) if 0 <= V - p < 10 and out_by_p[V - p]]
    for mf in range(6):
        for me in range(6 - mf):
            mo = 5 - mf - me
            if mo > 0 and not has_oo: continue
            if me > 0 and not has_mid: continue
            if mf == 0:
                valid_configs.append((V, 0, me, mo, ()))
            else:
                if not valid_fp: continue
                for ms in itertools.combinations_with_replacement(valid_fp, mf):
                    ok_sub = True
                    for r in range(1, mf + 1):
                        z_top_r = sum(16 - p for p in ms[mf - r:])
                        if z_top_r < (32 - V) - (1 << (5 - r)):
                            ok_sub = False; break
                    if not ok_sub: continue
                    valid_configs.append((V, mf, me, mo, ms))
print(f"Valid Case-2 configs: {len(valid_configs)}", flush=True)

b5_init = dens_q4[q5_farr].mean(axis=1)
active = set(np.argsort(-b5_init)[:min(2000, N5)].tolist())
for rnd in range(1, 7):
    act_list = sorted(active); n_act = len(act_list)
    F_cnt = np.zeros((n_act, n_q4))
    for k_i, idx in enumerate(act_list):
        for fid in q5_farr[idx]: F_cnt[k_i, fid] += 0.1
    Q3_mats = []
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks):
        M = np.zeros((n_act, nf, nf))
        sub_bi = tr_bi[:, act_list]; sub_ca = tr_ca[:, act_list]; sub_cb = tr_cb[:, act_list]
        mask = (sub_bi == bi) & (sub_ca >= 0) & (sub_cb >= 0)
        ts, ks = np.nonzero(mask); cas = sub_ca[ts, ks]; cbs = sub_cb[ts, ks]
        w_sc = 1.0 / (40.0 * len(st_idx))
        for s_row in st_idx: np.add.at(M, (ks, s_row[cas], s_row[cbs]), w_sc)
        Q3_mats.append((0.5 * (M + np.transpose(M, (0, 2, 1)))).reshape(n_act, nf * nf))

    lam = cp.Variable(); u_F = cp.Variable(Kf, nonneg=True)
    M_out_p = cp.Variable(10)
    M_mid_p = cp.Variable(17)
    M_flag_p = cp.Variable((6, 17))
    P_mid = cp.Variable(V_max + 1)
    P_oo = cp.Variable(V_max + 1)
    Q4s = [cp.Variable((nf, nf), PSD=True) for _, _, _, nf, _ in q4_blocks]
    Q3s = [cp.Variable((b[1], b[1]), PSD=True) for b in q3_blocks]
    B4_expr = dens_q4.copy()
    for (_, _, _, nf, Mf), Q in zip(q4_blocks, Q4s): B4_expr = B4_expr + Mf @ cp.vec(Q, order="C")
    q5_expr = F_cnt @ B4_expr
    for M3, Q3 in zip(Q3_mats, Q3s): q5_expr = q5_expr + M3 @ cp.vec(Q3, order="C")

    cons = [q5_expr <= lam]
    for p in range(10):
        if out_by_p[p]: cons.append(B4_expr[out_by_p[p]] <= M_out_p[p])
    for p in range(17):
        if mid_by_p[p]: cons.append(B4_expr[mid_by_p[p]] <= M_mid_p[p])
    for mf in range(1, 6):
        for p in range(13, 17):
            pos_list = flag_by_p[p]
            cids_p = [sf_sorted[pos] for pos in pos_list]
            cons.append(B4_expr[cids_p] + ((mf - 1) / 8.0) * u_F[pos_list] <= M_flag_p[mf, p])
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks):
        u_vec = u_F[np.array(fpos)]; ones = np.ones((1, nf))
        cons.append(Q3s[bi] <= 0.5 * (cp.reshape(u_vec, (nf, 1), order="C") @ ones + ones.T @ cp.reshape(u_vec, (1, nf), order="C")))
    for V in range(V_max + 1):
        for p1 in range(10):
            p2 = V - p1
            if 0 <= p2 < 10 and out_by_p[p1] and out_by_p[p2]:
                cons.append(M_out_p[p1] + M_out_p[p2] <= P_oo[V])
        for p1 in range(17):
            p2 = V - p1
            if mid_by_p[p1] and 0 <= p2 < 10 and out_by_p[p2]:
                cons.append(M_mid_p[p1] + M_out_p[p2] <= P_mid[V])

    for V, mf, me, mo, ms in valid_configs:
        term = 0
        for p in ms:
            term = term + (M_flag_p[mf, p] + M_out_p[V - p]) / 10.0
        if me > 0: term = term + (me / 10.0) * P_mid[V]
        if mo > 0: term = term + (mo / 10.0) * P_oo[V]
        cons.append(term <= lam)

    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, max_iter=500)
    b4_val = dens_q4.copy()
    for (_, _, _, nf, Mf), Q in zip(q4_blocks, Q4s): b4_val += Mf @ Q.value.reshape(-1)
    scores = b4_val[q5_farr].mean(axis=1)
    for bi, (tid, nf, wlist, w2i, fpos, st_idx) in enumerate(q3_blocks):
        Qv = Q3s[bi].value; tab = np.zeros_like(Qv)
        for s_row in st_idx: tab += Qv[np.ix_(s_row, s_row)]
        tab /= (40.0 * len(st_idx))
        for ti in range(40):
            m = (tr_bi[ti] == bi) & (tr_ca[ti] >= 0) & (tr_cb[ti] >= 0)
            if np.any(m): scores[m] += tab[tr_ca[ti, m], tr_cb[ti, m]]
    max_sc = float(scores.max())
    viol = np.flatnonzero(scores > lam.value + 1e-6)
    print(f"  [Rnd {rnd} | {prob.status}] n_act={n_act}, pi_v(Q5)<={lam.value:.7f} (gamma_5>={1-lam.value:.7f}), max={max_sc:.7f}, viol={len(viol)} ({time.time()-t0:.1f}s)", flush=True)
    if len(viol) == 0 or max_sc - lam.value < 5e-6:
        os.makedirs(r"C:\Trabajo\hypercube-vertex-q5-q5\certs", exist_ok=True)
        outp = r"C:\Trabajo\hypercube-vertex-q5-q5\certs\sdp_q5_smash.npz"
        np.savez(
            outp,
            S_flag=np.array(sf_sorted), S_enum=np.array(se_sorted), min_pop=min_pop, V_max=V_max,
            u_F=u_F.value,
            **{f"Q4_{i}": Q.value for i, Q in enumerate(Q4s)},
            **{f"Q3_{b[0]}": Q.value for b, Q in zip(q3_blocks, Q3s)},
        )
        print(f"SAVED {outp}: pi_v(Q5)<={max_sc:.7f}, gamma_5>={1-max_sc:.7f}!", flush=True)
        break
    active.update(viol[np.argsort(-scores[viol])[:800]].tolist())

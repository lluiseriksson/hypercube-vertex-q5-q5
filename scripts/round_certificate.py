"""
Exact Integer Gram Certificate Rounder for Cycle 16:
Certified Full-Q5 Flag-Algebra Bound for Q5-free Vertex Subsets of Q_n
(pi_v(Q_5) < 23/25 = 0.92, gamma_5 = lim CAN(n-5, n, 2)/2^n > 2/25 = 0.08).

Scale: S = 10^4, D = S^2 = 10^8, L4 = 768, L5 = 7680 (L5*D = 7.68e11).
- Exact integer Gram factors R_b (Q_b^int = R_b^T R_b >= 0) for all 11 Q4 blocks and 5 Q3->Q4 blocks.
- Exact integer u_F (over L4*D = 7.68e10) satisfying 2 * 768 * Q_t^int[a, b] <= u_F[c_a] + u_F[c_b].
  (Wait: keep u_F directly in raw Q_int scale D = 10^8: 2 * Q_t^int[a, b] <= u_F[c_a] + u_F[c_b]
   so u_F / D is the rational envelope, and (mf - 1)/8 * u_F / D = (mf - 1) * 96 * u_F / (768 * D)!)
- Exact integer evaluation of all 172 Zero-Covering + V-Coupled Case-2 configs AND all 498,762 Case-1 Q5 reps.
"""
import hashlib, itertools, json, math, os, time
from fractions import Fraction
import numpy as np

t0 = time.time()
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NPZ_PATH = os.path.join(ROOT, "certs", "sdp_q5_smash.npz")
CERT_PATH = os.path.join(ROOT, "certs", "cert_q5_vertex_q5.json")

S = 10000
D = S * S          # 10^8
L4 = 768           # 2 * 384 (divisible by 16 and 8)
L5 = 7680          # 10 * L4 (divisible by 40 * |Stab(tau)| for all tau since 40 * 48 = 1920 | 7680)
L4D = L4 * D
L5D = L5 * D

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

def round_psd_gram(Q, eig_tol=1e-9):
    Qs = 0.5 * (Q + Q.T)
    evals, evecs = np.linalg.eigh(Qs)
    keep = evals > eig_tol
    if not np.any(keep):
        return np.zeros((0, Q.shape[0]), dtype=np.int64)
    F = (np.sqrt(evals[keep])[:, None]) * evecs[:, keep].T
    R = np.rint(F * S).astype(np.int64)
    # Drop all-zero rows
    nz = np.any(R != 0, axis=1)
    return R[nz]

d = np.load(NPZ_PATH)
sf_sorted = [int(x) for x in d["S_flag"].tolist()]
se_sorted = [int(x) for x in d["S_enum"].tolist()]
S_flag = set(sf_sorted); S_enum = set(se_sorted)
min_pop = int(d["min_pop"]); V_max = int(d["V_max"])
Kf, Ke = len(sf_sorted), len(se_sorted)

autos3, autos4 = cube_autos(3), cube_autos(4)
valid4 = list(range(65536))
q4_canon = [-1] * 65536; q4_reps = []; q4_stabs = []; q4_orbsz = []
for c in valid4:
    if q4_canon[c] != -1: continue
    cid = len(q4_reps); q4_reps.append(c)
    st = []; orb = set()
    for mp in autos4:
        nc = 0; x = c
        while x: lsb = x & -x; nc |= (1 << mp[lsb.bit_length()-1]); x ^= lsb
        q4_canon[nc] = cid; orb.add(nc)
        if nc == c: st.append(mp)
    q4_stabs.append(st); q4_orbsz.append(len(orb))
n_q4 = len(q4_reps)
assert n_q4 == 402
pop_q4 = [bin(c).count("1") for c in q4_reps]

# Check canonical tier definitions
assert S_flag == {i for i in range(n_q4) if pop_q4[i] >= 13}
assert S_enum == {i for i in range(n_q4) if pop_q4[i] >= 10 or q4_orbsz[i] <= 64}

# 1. Round Q4 blocks and compute exact integer B4_num (over L4*D = 768 * 10^8)
q4_block_specs = []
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
    for t in type_reps:
        q4_block_specs.append((s, m, t, 1 << (nm - ns), ns, nm, theta_list))

B4_num = [pop_q4[hid] * (L4 // 16) * D for hid in range(n_q4)]  # pop/16 = pop * 48 * D / (768 * D)
q4_json = []
K_diag = {(0, 2): 0, (1, 2): 0, (2, 3): 0}
for bi, (s, m, t, nf, ns, nm, theta_list) in enumerate(q4_block_specs):
    R = round_psd_gram(d[f"Q4_{bi}"])
    Qint = R.T @ R  # exact int64
    diag_max = int(np.max(np.diag(Qint))) if R.shape[0] > 0 else 0
    if diag_max > K_diag[(s, m)]: K_diag[(s, m)] = diag_max
    q4_json.append({"s": s, "m": m, "t": t, "nf": nf, "R": R.tolist()})
    if R.shape[0] == 0: continue
    for hid, Hc in enumerate(q4_reps):
        acc = 0
        for vs, ab in theta_list:
            if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t: continue
            for vA, vB in ab:
                fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                acc += int(Qint[fa, fb]) + int(Qint[fb, fa])
        B4_num[hid] += acc
print(f"Rounded 11 Q4 blocks: K_diag={K_diag} ({time.time()-t0:.1f}s)", flush=True)

# 2. Q3 types, stabilizers, and round Q3->Q4 blocks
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

q4_to_sf = {fid: pos for pos, fid in enumerate(sf_sorted)}
active_wings = [set() for _ in range(len(q3_reps))]
for tid, rep in enumerate(q3_reps):
    for w in range(256):
        if q4_canon[rep | (w << 8)] in S_flag: active_wings[tid].add(w)

q3_blocks = []
q3_json = []
K34 = 0
# First compute exact rounded Q3_int matrices and raw u_F_int
u_F_float = d["u_F"]
u_F_int = [max(0, int(math.ceil(float(x) * D))) for x in u_F_float]

for tid in range(len(q3_reps)):
    if len(active_wings[tid]) <= 1: continue
    wlist = sorted(active_wings[tid]); w2i = {w: i for i, w in enumerate(wlist)}
    nf = len(wlist)
    fpos = [q4_to_sf[q4_canon[q3_reps[tid] | (w << 8)]] for w in wlist]
    st = stabs[tid]
    st_idx = [[w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wlist] for mp in st]
    R = round_psd_gram(d[f"Q3_{tid}"])
    Qint = R.T @ R
    diag_max = int(np.max(np.diag(Qint))) if R.shape[0] > 0 else 0
    if diag_max > K34: K34 = diag_max
    # Stabilizer-averaged exact integer table scaled to L5*D (factor = L5 // (40 * len(st)) = 192 // len(st))
    # Note: Qint is symmetric (R^T R), so (Qint[a,b]+Qint[b,a])/2 = Qint[a,b]!
    assert 192 % len(st) == 0
    mul = 192 // len(st)
    Qavg_L5 = np.zeros((nf, nf), dtype=np.int64)
    for s_row in st_idx:
        sr = np.array(s_row, dtype=np.int32)
        Qavg_L5 += Qint[np.ix_(sr, sr)]
    Qavg_L5 *= mul
    # Verify / tighten integer envelope: 2 * Qint[a, b] <= u_F_int[fpos[a]] + u_F_int[fpos[b]]
    # (Wait: since Qavg = (1/|Stab|) sum Q[s(a), s(b)] and fpos[s(a)] == fpos[a] for all s in Stab,
    #  2 * Qint[a, b] <= u_F_int[fpos[a]] + u_F_int[fpos[b]] FOR ALL a<=b AUTOMATICALLY implies
    #  2 * Qavg_int[a, b] <= u_F_int[fpos[a]] + u_F_int[fpos[b]]!)
    for a in range(nf):
        pa = fpos[a]
        for b in range(a, nf):
            pb = fpos[b]
            val2 = 2 * int(Qint[a, b])
            if val2 > u_F_int[pa] + u_F_int[pb]:
                deficit = val2 - (u_F_int[pa] + u_F_int[pb])
                if pa == pb:
                    u_F_int[pa] += (deficit + 1) // 2
                else:
                    u_F_int[pa] += (deficit + 1) // 2
                    u_F_int[pb] += deficit // 2
    q3_blocks.append((tid, nf, wlist, w2i, fpos, st_idx, Qint, Qavg_L5))
    q3_json.append({"tid": tid, "rep": q3_reps[tid], "nf": nf, "R": R.tolist()})

# Double check ALL pairwise envelopes hold strictly!
env_count = 0
for tid, nf, wlist, w2i, fpos, st_idx, Qint, _ in q3_blocks:
    for a in range(nf):
        for b in range(a, nf):
            assert 2 * int(Qint[a, b]) <= u_F_int[fpos[a]] + u_F_int[fpos[b]]
            env_count += 1
print(f"Rounded {len(q3_blocks)} Q3->Q4 blocks: K34={K34}, verified {env_count:,} integer envelopes ({time.time()-t0:.1f}s)", flush=True)

# 3. Exact Integer Case-2 Check across ALL 172 Zero-Covering + V-Coupled multiset configs!
mid_idx = [i for i in se_sorted if i not in S_flag]
out_idx = [i for i in range(n_q4) if i not in S_enum]
out_by_p = {p: [i for i in out_idx if pop_q4[i] == p] for p in range(17)}
mid_by_p = {p: [i for i in mid_idx if pop_q4[i] == p] for p in range(17)}
flag_by_p = {p: [pos for pos, i in enumerate(sf_sorted) if pop_q4[i] == p] for p in range(17)}

# Exact maxima over L4*D = 768 * 10^8!
# Note: (mf - 1)/8 * (u_F_int / D) = (mf - 1) * 96 * u_F_int / (768 * D)!
M_out_p = {p: max(B4_num[i] for i in out_by_p[p]) for p in range(10) if out_by_p[p]}
M_mid_p = {p: max(B4_num[i] for i in mid_by_p[p]) for p in range(17) if mid_by_p[p]}
M_flag_p = {}
for mf in range(1, 6):
    for p in range(13, 17):
        M_flag_p[(mf, p)] = max(B4_num[sf_sorted[pos]] + (mf - 1) * 96 * u_F_int[pos] for pos in flag_by_p[p])

P_oo = {}
P_mid = {}
for V in range(V_max + 1):
    oo_vals = [M_out_p[p1] + M_out_p[V - p1] for p1 in range(10) if p1 in M_out_p and (V - p1) in M_out_p]
    if oo_vals: P_oo[V] = max(oo_vals)
    mid_vals = [M_mid_p[p1] + M_out_p[V - p1] for p1 in range(17) if p1 in M_mid_p and (V - p1) in M_out_p]
    if mid_vals: P_mid[V] = max(mid_vals)

max_c2_L5 = -10**30
max_c2_cfg = None
n_c2_cfgs = 0
for V in range(V_max + 1):
    valid_fp = [p for p in range(13, 17) if (V - p) in M_out_p]
    for mf in range(6):
        for me in range(6 - mf):
            mo = 5 - mf - me
            if mo > 0 and V not in P_oo: continue
            if me > 0 and V not in P_mid: continue
            if mf == 0:
                val = (me * P_mid.get(V, 0)) + (mo * P_oo.get(V, 0))
                n_c2_cfgs += 1
                if val > max_c2_L5: max_c2_L5 = val; max_c2_cfg = (V, 0, me, mo, ())
            else:
                if not valid_fp: continue
                for ms in itertools.combinations_with_replacement(valid_fp, mf):
                    ok_sub = True
                    for r in range(1, mf + 1):
                        if sum(16 - p for p in ms[mf - r:]) < (32 - V) - (1 << (5 - r)):
                            ok_sub = False; break
                    if not ok_sub: continue
                    val = sum(M_flag_p[(mf, p)] + M_out_p[V - p] for p in ms)
                    if me > 0: val += me * P_mid[V]
                    if mo > 0: val += mo * P_oo[V]
                    n_c2_cfgs += 1
                    if val > max_c2_L5: max_c2_L5 = val; max_c2_cfg = (V, mf, me, mo, ms)
# Note: dividing by 10 means value is over 10 * L4 * D = L5 * D!
print(f"Exact Case-2 max over {n_c2_cfgs} configs: {max_c2_L5} / {L5D} = {max_c2_L5/L5D:.10f} at {max_c2_cfg}", flush=True)

# 4. Exact Integer Case-1 Evaluation across ALL 498,762 Q5 orbit representatives!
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

q4_canon_np = np.array(q4_canon, dtype=np.int32)
vl = np.array([c for c in valid4 if q4_canon[c] in S_enum], dtype=np.int32)
q5_list = []; q5_faces = []
for cid0 in se_sorted:
    c0 = q4_reps[cid0]
    ok_mask = (q4_canon_np[vl] >= cid0)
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
        fids = [cid0, q4_canon[c1i]]
        for fi in range(8):
            sub_m = c0_part[fi] | sum((1 << j) for j, v in cq4_hi_idx[fi] if (c1i >> v) & 1)
            fids.append(q4_canon[sub_m])
        q5_list.append(c0 | (c1i << 16))
        q5_faces.append(fids)
N5 = len(q5_list)
q5_arr = np.array(q5_list, dtype=np.uint32)
q5_farr = np.array(q5_faces, dtype=np.int16)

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

B4_np = np.array(B4_num, dtype=np.int64)
scores = B4_np[q5_farr].sum(axis=1, dtype=np.int64)  # sum of 10 B4_num -> over 10*L4*D = L5*D!
for vC, vA, vB in q5_q3_triples:
    mC = extract8(q5_arr, vC); mA = extract8(q5_arr, vA); mB = extract8(q5_arr, vB)
    bis = m3_bi[mC]; cas = m3_comp[mC, mA]; cbs = m3_comp[mC, mB]
    for bi in range(len(q3_blocks)):
        m = (bis == bi) & (cas >= 0) & (cbs >= 0)
        if np.any(m):
            scores[m] += q3_blocks[bi][7][cas[m], cbs[m]]

max_c1_L5 = int(scores.max())
lam0_L5 = max(max_c1_L5, max_c2_L5)
lam0_frac = Fraction(lam0_L5, L5D)
gamma5_frac = 1 - lam0_frac
print(f"Exact Case-1 max over {N5:,} reps: {max_c1_L5} / {L5D} = {max_c1_L5/L5D:.10f}", flush=True)
print(f"CERTIFIED pi_v(Q5) <= {lam0_frac} = {float(lam0_frac):.12f}", flush=True)
print(f"CERTIFIED gamma_5  >= {gamma5_frac} = {float(gamma5_frac):.12f}", flush=True)
assert lam0_frac < Fraction(23, 25), "Failed to beat 23/25!"

# Compute finite-n error bound & exact thresholds!
# Formula: for all n >= 5,
#   pi_v(Q_n, Q_5) <= lam0 + ((4n - 6)/((n-2)*(n-3))) * K02/D + K12/(D*(n-2)) + K23/(D*(n-3)) + K34/(D*(n-4))
K02, K12, K23 = K_diag[(0, 2)], K_diag[(1, 2)], K_diag[(2, 3)]
def finite_gamma5_lb(n):
    ub = (lam0_frac
          + Fraction(4 * n - 6, (n - 2) * (n - 3)) * Fraction(K02, D)
          + Fraction(K12, D * (n - 2))
          + Fraction(K23, D * (n - 3))
          + Fraction(K34, D * (n - 4)))
    return 1 - ub

for name, target in [("1/32 (0.03125)", Fraction(1, 32)),
                     ("7/128 (0.0546875, CAN(6,11,2))", Fraction(7, 128)),
                     ("33/512 (0.064453125, CAN(7,12,2))", Fraction(33, 512)),
                     ("1/14 (0.0714286)", Fraction(1, 14)),
                     ("1/13 (0.0769231)", Fraction(1, 13)),
                     ("2/25 (0.0800000)", Fraction(2, 25))]:
    n = 5
    while finite_gamma5_lb(n) <= target: n += 1
    print(f"  Threshold gamma_5(n) > {name}: n >= {n} (at n-1={float(finite_gamma5_lb(n-1)):.8f}, at n={float(finite_gamma5_lb(n)):.8f})", flush=True)

cert = {
    "schema": "hypercube-vertex-q5-q5-v1",
    "scale_S": S,
    "denom_D": D,
    "L4": L4,
    "L5": L5,
    "min_pop": min_pop,
    "V_max": V_max,
    "S_flag": sf_sorted,
    "S_enum": se_sorted,
    "u_F_int": u_F_int,
    "q4_blocks": q4_json,
    "q3_blocks": q3_json,
    "claimed": {
        "lam0_num_L5D": lam0_L5,
        "lam0_frac": [lam0_frac.numerator, lam0_frac.denominator],
        "gamma5_frac": [gamma5_frac.numerator, gamma5_frac.denominator],
        "max_c1_L5D": max_c1_L5,
        "max_c2_L5D": max_c2_L5,
        "n_case1_reps": N5,
        "n_case2_configs": n_c2_cfgs,
        "n_envelopes": env_count,
        "K02": K02, "K12": K12, "K23": K23, "K34": K34,
        "M_out_p": {str(k): int(v) for k, v in M_out_p.items()},
        "M_mid_p": {str(k): int(v) for k, v in M_mid_p.items()},
        "M_flag_p": {f"{mf}_{p}": int(v) for (mf, p), v in M_flag_p.items()},
    },
}
raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
open(CERT_PATH, "wb").write(raw)
sha = hashlib.sha256(raw).hexdigest()
print(f"WROTE {CERT_PATH}: {len(raw):,} bytes, SHA-256={sha} ({time.time()-t0:.1f}s)", flush=True)

# Certified Full-$Q_5$ Flag-Algebra Bound for the Final Open Ellis–Ivan–Leader Dimension ($d = 5$): $\pi_v(Q_5) < 23/25$ and $\gamma_5 > 2/25$

[![Verify Certificate and Lean 4 Proofs](https://github.com/lluiseriksson/hypercube-vertex-q5-q5/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-vertex-q5-q5/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Main Result

Following the disproof of the folklore conjecture $\gamma_d = 1/(d+1)$ for all $d \ge 6$ by Ellis, Ivan, and Leader (2024–2025), dimensions $d \in \{3, 4, 5\}$ remain the only open cases. Completing our certified full-flag-algebra trilogy across all three open dimensions ($d = 3$: `ARR-2026-6WJNQG797D8KAT3M`, $d = 4$: `ARR-2026-0AS3B7AFDC99891X`, and now $d = 5$), we establish:

$$\limsup_{n\to\infty}\pi_v(Q_n, Q_5) \;\le\; \frac{183{,}907{,}429}{200{,}000{,}000} \;=\; 0.919537145 \;<\; \frac{23}{25} \;=\; 0.92,$$

$$\gamma_5 \;=\; \lim_{n\to\infty}\frac{\mathrm{CAN}(n-5, n, 2)}{2^n} \;\ge\; \frac{16{,}092{,}571}{200{,}000{,}000} \;=\; 0.080462855 \;>\; \frac{2}{25} \;=\; 0.08,$$

together with an explicit finite-$n$ lower bound valid for every $n \ge 5$, strictly exceeding $1/32$ ($n \ge 470$), $7/128$ (`CAN(6,11,2)/2^{11}`, $n \ge 894$), $33/512$ (`CAN(7,12,2)/2^{12}`, $n \ge 1{,}437$), $1/14$ ($n \ge 2{,}544$), $1/13$ ($n \ge 6{,}487$), and $2/25$ ($n \ge 49{,}586$).

### Key Architectural Advances
1. **Hamming-Ball Case-2 Vertex-Count Cap ($V \le 22$):** Formally proved in Lean 4 (`hamming_ball_cap_q5`).
2. **Exact Vertex-Count Coupled Opposite-Pair Decomposition:** Every opposite $Q_4$-facet pair satisfies $|F_a^0| + |F_a^1| = V$ (`opposite_pair_vertex_sum`).
3. **Pure-$S_{\mathrm{flag}}$ Zero-Covering Inequality:** Formally proved in Lean 4 (`zero_covering_q5`), reducing Case 2 to `172` exact integer multiset configurations (all `172` formally verified inside Lean 4 by `case2_all_172_configs_verified`).

## Verification

### 1. Dual AST-Audited Zero-Float Pure-Stdlib Python Verifiers (`~15.5s` combined)
```bash
python3 verify/verify_zero_float.py
python3 verify/verify_cross_and_invariance.py
```
- Certificate: `certs/cert_q5_vertex_q5.json` (`38,803` bytes, SHA-256 `ac3e345365df910bf18b94c36e178534e604a2c9c2342a2e87c33bbb55385966`)
- Verified: `402` $Q_4$ classes, `11` $Q_4$ blocks, `5` $Q_3 \to Q_4$ blocks, `5,209` exact integer pairwise envelopes, `172` Case-2 configs, and `498,762` Case-1 $Q_5$ orbit reps covering `1,815,486` valid pairs (`0` omitted).

### 2. Lean 4.31.0 Formalization (`HypercubeVertexQ5/`)
Formalizes **22 theorems** with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`):
```bash
lake exe cache get
lake build HypercubeVertexQ5
lake env lean CheckAxioms.lean
```

## License
MIT License (see [LICENSE](LICENSE)).

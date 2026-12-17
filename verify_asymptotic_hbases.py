#!/usr/bin/env python3
"""
Independent deterministic verifier for:
"Asymptotic Optimality for Finite Additive h-Bases, the Postage Stamp Problem,
 and Directed Circulant Graphs"

Checks from literal definitions (zero external dependencies, Python 3 stdlib only):
  1. Cyclotomic unit-difference polynomial identity in Z[X] / (Phi_p(X)).
  2. Unimodularity (L * L^{-1} = I) of cyclotomic Vandermonde block matrices.
  3. Exact integer Base-t Carry Reduction Lemma (exhaustive on small moduli + stress test on T=10^24).
  4. End-to-end CRT Amplification on concrete cyclic groups Z/(w * t^(h*(p-1)))Z.
  5. End-to-end Non-Negative Base-b Transfer for the Postage Stamp Problem on [0, n].
  6. Two-Stage Finite Seed inequalities (exact integer bounds for h = 3..300) + literal small-instance check.
  7. Exhaustive verification of all explicit small-order record seeds (h = 2, 3, 4, 5) and exact table values.
"""

import itertools
import math
import random
from fractions import Fraction


# =============================================================================
# Linear algebra helpers over exact integers
# =============================================================================

def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k_len = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(k_len)) for j in range(m)] for i in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_pow(A, e):
    n = len(A)
    R = mat_eye(n)
    base = A
    while e > 0:
        if e & 1:
            R = mat_mul(R, base)
        base = mat_mul(base, base)
        e >>= 1
    return R


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_inv_int(A):
    """Exact Gauss-Jordan inverse over Q, asserting integral inverse and |det| = 1."""
    n = len(A)
    M = [
        [Fraction(A[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        assert piv is not None, "Singular matrix"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    assert abs(det) == 1, f"Non-unimodular determinant: {det}"
    inv = []
    for i in range(n):
        row = []
        for j in range(n):
            val = M[i][n + j]
            assert val.denominator == 1, f"Non-integer inverse entry {val}"
            row.append(val.numerator)
        inv.append(row)
    assert mat_mul(A, inv) == mat_eye(n)
    assert mat_mul(inv, A) == mat_eye(n)
    return inv


# =============================================================================
# 1. Cyclotomic unit-difference identity in Z[X] / (Phi_p(X))
# =============================================================================

def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_mod_phi_p(a, p):
    """Reduce polynomial a(X) modulo Phi_p(X) = 1 + X + ... + X^{p-1}."""
    d = p - 1
    # First reduce exponents mod p using X^p = 1
    rem_p = [0] * p
    for idx, coeff in enumerate(a):
        rem_p[idx % p] += coeff
    # Subtract rem_p[p-1] * Phi_p(X) so degree < p-1
    c = rem_p[d]
    return [rem_p[i] - c for i in range(d)]


def verify_cyclotomic_units():
    print("[1/7] Verifying cyclotomic unit-difference identity for primes p in {3, 5, 7, 11, 13}...")
    for p in [3, 5, 7, 11, 13]:
        d = p - 1
        one = [1] + [0] * (d - 1)
        count = 0
        for r in range(p):
            for rp in range(r + 1, p):
                m = rp - r
                k = pow(m, -1, p)
                # alpha_{rp} - alpha_r = sum_{j=r}^{rp-1} X^j
                diff_poly = [1 if r <= j < rp else 0 for j in range(rp)]
                # beta = X^{p - r} * sum_{i=0}^{k-1} X^{i*m}
                max_deg = (p - r) + (k - 1) * m
                beta_poly = [0] * (max_deg + 1)
                for i in range(k):
                    beta_poly[(p - r) + i * m] += 1
                prod = poly_mod_phi_p(poly_mul(diff_poly, beta_poly), p)
                assert prod == one, f"Failed unit identity for p={p}, r={r}, rp={rp}: {prod}"
                count += 1
        print(f"  p={p:2d}: all {count:2d} pairs (r < r') verified exactly in Z[X]/(Phi_p(X)).")


# =============================================================================
# 2. Cyclotomic Vandermonde block unimodularity
# =============================================================================

def build_cyclotomic_matrices(p):
    d = p - 1
    Z = [[0] * d for _ in range(d)]
    for i in range(d - 1):
        Z[i + 1][i] = 1
    for i in range(d):
        Z[i][d - 1] = -1
    M_list = []
    cur = [[0] * d for _ in range(d)]
    Zpow = mat_eye(d)
    for _ in range(p):
        M_list.append([row[:] for row in cur])
        cur = mat_add(cur, Zpow)
        Zpow = mat_mul(Zpow, Z)
    return M_list


def build_vandermonde_block(M_list, indices, h):
    d = len(M_list[0])
    n = h * d
    L = [[0] * n for _ in range(n)]
    for col_blk, r in enumerate(indices):
        Mr = M_list[r]
        for row_blk in range(h):
            P = mat_pow(Mr, row_blk)
            for i in range(d):
                for j in range(d):
                    L[row_blk * d + i][col_blk * d + j] = P[i][j]
    return L


def verify_vandermonde_unimodularity():
    print("[2/7] Verifying cyclotomic Vandermonde unimodularity and carry constants C(h, p)...")
    for p, h in [(3, 2), (3, 3), (5, 2), (5, 3), (5, 4), (7, 2), (7, 3)]:
        d = p - 1
        n = h * d
        M_list = build_cyclotomic_matrices(p)
        N = [[1 if i == j + 1 else 0 for j in range(n)] for i in range(n)]
        max_C = 0
        tuples = list(itertools.combinations(range(p), h))
        for comb in tuples:
            L = build_vandermonde_block(M_list, comb, h)
            Linv = mat_inv_int(L)
            M_mat = mat_mul(mat_mul(Linv, N), L)
            C = max(sum(abs(x) for x in row) for row in M_mat)
            max_C = max(max_C, C)
        print(f"  p={p}, h={h} (dim={n:2d}): all {len(tuples):2d} tuples unimodular (|det|=1), C(h,p) = {max_C}.")


# =============================================================================
# 3. Exact Integer Base-t Carry Reduction Lemma
# =============================================================================

def build_At_Pt(n, t):
    N = [[1 if i == j + 1 else 0 for j in range(n)] for i in range(n)]
    At = [[(t if i == j else 0) - N[i][j] for j in range(n)] for i in range(n)]
    Pt = [[(t ** (n - 1 - (i - j))) if i >= j else 0 for j in range(n)] for i in range(n)]
    assert mat_mul(At, Pt) == [[(t ** n) if i == j else 0 for j in range(n)] for i in range(n)]
    return N, At, Pt


def verify_carry_reduction():
    print("[3/7] Verifying exact integer Base-t Carry Reduction Lemma...")
    # 3a. Exhaustive verification for p=3, h=2, t=3 (T=81) and p=3, h=3, t=3 (T=729)
    for p, h, t in [(3, 2, 3), (3, 3, 3)]:
        d = p - 1
        n = h * d
        T = t ** n
        M_list = build_cyclotomic_matrices(p)
        N, At, Pt = build_At_Pt(n, t)
        for comb in itertools.combinations(range(p), h):
            L = build_vandermonde_block(M_list, comb, h)
            Linv = mat_inv_int(L)
            M_mat = mat_mul(mat_mul(Linv, N), L)
            C = max(sum(abs(x) for x in row) for row in M_mat)
            B = [[(t if i == j else 0) - M_mat[i][j] for j in range(n)] for i in range(n)]
            Qt = mat_mul(mat_mul(Linv, Pt), L)
            assert mat_mul(B, Qt) == [[T if i == j else 0 for j in range(n)] for i in range(n)]
            for y in range(T):
                v = [y] + [0] * (n - 1)
                Linv_v = mat_vec(Linv, v)
                u = mat_vec(Qt, Linv_v)
                q_vec = [uj // T for uj in u]
                Bq = mat_vec(B, q_vec)
                w = [Linv_v[i] - Bq[i] for i in range(n)]
                for wi in w:
                    assert -C <= wi <= t + C - 1, f"Bound failed: {wi}"
                Lw = mat_vec(L, w)
                pi_val = sum(Lw[m] * (t ** m) for m in range(n)) % T
                assert pi_val == y, f"Congruence failed: {pi_val} != {y}"
        print(f"  EXHAUSTIVE p={p}, h={h}, t={t}: all {T} residues mod {T} verified for all {math.comb(p, h)} tuples!")

    # 3b. Huge-modulus stress test: p=5, h=3, t=100 (T = 10^24)
    p, h, t = 5, 3, 100
    d = p - 1
    n = h * d
    T = t ** n
    M_list = build_cyclotomic_matrices(p)
    N, At, Pt = build_At_Pt(n, t)
    comb = (0, 2, 4)
    L = build_vandermonde_block(M_list, comb, h)
    Linv = mat_inv_int(L)
    M_mat = mat_mul(mat_mul(Linv, N), L)
    C = max(sum(abs(x) for x in row) for row in M_mat)
    B = [[(t if i == j else 0) - M_mat[i][j] for j in range(n)] for i in range(n)]
    Qt = mat_mul(mat_mul(Linv, Pt), L)
    rng = random.Random(20261215)
    for _ in range(1000):
        y = rng.randrange(T)
        v = [y] + [0] * (n - 1)
        Linv_v = mat_vec(Linv, v)
        u = mat_vec(Qt, Linv_v)
        q_vec = [uj // T for uj in u]
        Bq = mat_vec(B, q_vec)
        w = [Linv_v[i] - Bq[i] for i in range(n)]
        for wi in w:
            assert -C <= wi <= t + C - 1
        Lw = mat_vec(L, w)
        assert sum(Lw[m] * (t ** m) for m in range(n)) % T == y
    print(f"  STRESS TEST p=5, h=3, t=100 (T=10^24), comb={comb}: 1000/1000 random targets exact in [{-C}, {t + C - 1}]!")


# =============================================================================
# 4. End-to-end CRT Amplification on concrete cyclic groups
# =============================================================================

def verify_crt_amplification():
    print("[4/7] Verifying literal end-to-end CRT Amplification on Z/(w * t^(hd))Z...")
    # Example: h=2, w=3, W=(0,1,2) (strict 2-sum cover of Z/3Z), p=3 (d=2), t=2 (gcd(2,3)=1, T=16, M=48)
    # Use exact C = 4 (or minimal padding verified directly)
    p, h, w, t = 3, 2, 3, 2
    W = [0, 1, 2]
    d = p - 1
    n = h * d
    T = t ** n
    M_mod = w * T
    assert math.gcd(w, T) == 1
    M_list = build_cyclotomic_matrices(p)
    N = [[1 if i == j + 1 else 0 for j in range(n)] for i in range(n)]
    C = 0
    for comb in itertools.combinations(range(p), h):
        L = build_vandermonde_block(M_list, comb, h)
        Linv = mat_inv_int(L)
        M_mat = mat_mul(mat_mul(Linv, N), L)
        C = max(C, max(sum(abs(x) for x in row) for row in M_mat))
    # Build E_r(t)
    E = []
    for r in range(len(W)):
        Mr = M_list[r]
        s_set = set()
        for u in itertools.product(range(-C, t + C), repeat=d):
            # B_r u = (u, Mr u)
            v1 = list(u)
            v2 = mat_vec(Mr, v1)
            vec = v1 + v2
            val = sum(vec[m] * (t ** m) for m in range(n)) % T
            s_set.add(val)
        E.append(s_set)
    # CRT lift into Z/M_mod Z
    inv_T_mod_w = pow(T, -1, w)
    inv_w_mod_T = pow(w, -1, T)
    blocks = []
    A = set()
    for r, b_r in enumerate(W):
        blk = set()
        for y in E[r]:
            z = (b_r * T * inv_T_mod_w + y * w * inv_w_mod_T) % M_mod
            blk.add(z)
            A.add(z)
        blocks.append(blk)
    # Check literally that strict 2-fold sumset across distinct blocks covers ALL of Z/M_mod Z
    cov = set()
    for i in range(len(W)):
        for j in range(i + 1, len(W)):
            for x in blocks[i]:
                for y in blocks[j]:
                    cov.add((x + y) % M_mod)
    assert len(cov) == M_mod, f"CRT coverage failed: {len(cov)}/{M_mod}"
    print(f"  LITERAL END-TO-END CRT: h=2, w=3, p=3, t=2 => Z/{M_mod}Z 100% covered ({len(cov)}/{M_mod})!")


# =============================================================================
# 5. End-to-end Non-Negative Base-b Transfer (Postage Stamp Problem)
# =============================================================================

def verify_nonneg_transfer():
    print("[5/7] Verifying literal Non-Negative Base-b Transfer for Postage Stamp Problem...")
    # Test h=3 (using cyclic 2-basis of Z/56Z) and h=4 (using cyclic 3-basis of Z/63Z)
    cases = [
        (3, 56, [0, 2, 6, 7, 18, 21, 28, 35, 38, 49, 50, 54], 500),
        (4, 63, [0, 7, 22, 31, 35, 41, 47, 52, 55], 600),
    ]
    for h, b, A_cyc, N_target in cases:
        assert all(0 <= x < b for x in A_cyc)
        # Verify A_cyc is an (h-1)-basis of Z/bZ
        S_cyc = {0}
        for _ in range(h - 1):
            S_cyc = {(x + y) % b for x in S_cyc for y in A_cyc}
        assert len(S_cyc) == b
        # Build non-negative S = A_cyc U {c*b : 0 <= c <= N_target // b} U D
        M_top = N_target // b
        C_top = [c * b for c in range(M_top + 1)]
        # Trivial base-r non-negative h-basis D of [0, (h-2)*b]
        B_small = (h - 2) * b
        r_base = 1
        while r_base ** h <= B_small:
            r_base += 1
        D = {0}
        for e in range(h):
            for digit in range(r_base):
                D.add(digit * (r_base ** e))
        S_set = set(A_cyc) | set(C_top) | D
        assert all(x >= 0 for x in S_set)
        # Compute literal h-fold sumset h*S_set (pruned to <= N_target)
        reached = {0}
        for _ in range(h):
            reached = {x + y for x in reached for y in S_set if x + y <= N_target}
        missing = [x for x in range(N_target + 1) if x not in reached]
        assert not missing, f"Missing integers for h={h}: {missing[:10]}"
        print(f"  LITERAL POSTAGE STAMP h={h}, b={b}, [0, {N_target}]: |S|={len(S_set)}, 0 missing (100% non-negative)!")


# =============================================================================
# 6. Two-Stage Finite Seed Inequalities + Small-Instance Literal Check
# =============================================================================

def verify_two_stage_bounds():
    print("[6/7] Verifying Two-Stage Finite Seed exact integer bounds for h = 3..300...")
    for h in range(3, 301):
        s1 = h * h
        K = h
        C = math.comb(s1, h - 1)
        w = C // K
        assert C >= K * w
        assert 2 * w * math.factorial(h) >= h ** (2 * h - 2), f"Lower bound failed at h={h}"
        assert w < (h + 1) ** (2 * h - 3), f"Upper bound failed at h={h}"
    print("  EXACT INTEGER INEQUALITIES 2*w*h! >= h^(2h-2) and w < (h+1)^(2h-3) verified for ALL h = 3..300!")

    # Also verify exact Stage 1 & Stage 2 formulas literally on a small instance: h=3, s1=4, w=3, K=2
    # comb(4, 2) = 6 >= 2 * 3 = 6!
    h_sm, s1_sm, w_sm, K_sm = 3, 4, 3, 2
    M_sm = math.comb(s1_sm, h_sm - 1)
    assert M_sm == 6 >= K_sm * w_sm
    total_X = [0] * w_sm
    total_X2 = [0] * w_sm
    pos_cnt = [0] * w_sm
    best_S1 = None
    for omega in itertools.product(range(w_sm), repeat=s1_sm):
        counts = [0] * w_sm
        for comb in itertools.combinations(range(s1_sm), h_sm - 1):
            counts[sum(omega[i] for i in comb) % w_sm] += 1
        S1 = {x for x in range(w_sm) if counts[x] > 0}
        if best_S1 is None or len(S1) > len(best_S1):
            best_S1 = S1
        for x in range(w_sm):
            total_X[x] += counts[x]
            total_X2[x] += counts[x] ** 2
            if counts[x] > 0:
                pos_cnt[x] += 1
    for x in range(w_sm):
        assert total_X[x] == M_sm * (w_sm ** (s1_sm - 1))
        assert total_X2[x] == (w_sm ** (s1_sm - 2)) * (M_sm * M_sm + M_sm * (w_sm - 1))
        assert (K_sm + 1) * pos_cnt[x] >= K_sm * (w_sm ** s1_sm)
    assert (K_sm + 1) * len(best_S1) >= K_sm * w_sm
    print(f"  LITERAL STAGE-1 MOMENT CHECK (h={h_sm}, s1={s1_sm}, w={w_sm}, K={K_sm}): exact first/second moments verified!")


# =============================================================================
# 7. Exact Verification of Concrete Small-Order Record Seeds & Manuscript Table
# =============================================================================

def verify_record_seeds_and_tables():
    print("[7/7] Verifying all explicit small-order record seeds and printing exact manuscript table values...")
    seeds = [
        (2, 56, [0, 2, 6, 7, 18, 21, 28, 35, 38, 49, 50, 54], Fraction(3, 8)),
        (3, 63, [0, 7, 22, 31, 35, 41, 47, 52, 55], Fraction(9, 125)),
        (4, 97, [0, 8, 12, 45, 46, 47, 52, 67, 82], Fraction(13, 1296)),
        (5, 310, [0, 9, 14, 97, 101, 105, 128, 159, 182, 194, 210], Fraction(17, 16807)),
    ]
    print("\n  --- Table 2 (Manuscript): Cyclic h-bases & Directed Circulant Graphs ---")
    for h, w, W, old_LD in seeds:
        s = len(W)
        assert len(set(W)) == s, "Duplicate elements in W"
        assert all(0 <= x < w for x in W)
        cov = set()
        for comb in itertools.combinations(range(s), h):
            cov.add(sum(W[i] for i in comb) % w)
        assert len(cov) == w, f"Seed h={h} failed coverage: {len(cov)}/{w}"
        new_LD = Fraction(w, s ** h)
        assert new_LD > old_LD
        old_LS = float(1 / old_LD) ** (1.0 / h)
        new_LS = s / (w ** (1.0 / h))
        old_RD = h * (float(old_LD) ** (1.0 / h))
        new_RD = h * (float(new_LD) ** (1.0 / h))
        gain_pct = (float(new_LD) / float(old_LD) - 1.0) * 100.0
        print(
            f"  h={h}: s={s:2d}, w={w:3d}, p_min={next(p for p in [2,3,5,7,11,13,17] if p >= s):2d} | "
            f"L_D^-: {old_LD} ({float(old_LD):.6f}) -> {new_LD} ({float(new_LD):.6f}, +{gain_pct:.1f}%) | "
            f"L_S^-: {old_LS:.6f} -> {new_LS:.6f} | "
            f"R_D^-: {old_RD:.6f} -> {new_RD:.6f}"
        )

    print("\n  --- Table 3 (Manuscript): Classical Postage Stamp Problem F_h(n) and n(h, k) ---")
    # Previous records for postage stamp problem at h = 3, 4, 5, 6:
    # h=3: Windecker/Hofmeister: 4/81 = 0.049383, F_3 <= (81/4)^(1/3) = 2.725681
    # h=4: Kohonen (2017) squared: (85/294)^2 = 7225/86436 = 0.005224 (Wait: 85/294 is for k/2, check!)
    # CAREFUL! Check Kohonen-squared for h=4!
    # If A1 is a 2-basis of [0, M1] of size k1 ~ sqrt(294/85) M1^(1/2),
    # and A2 = M1 * A1 is a 2-basis of [0, M1^2] of size k1,
    # then A1 U A2 is a 4-basis of [0, M1^2] of size 2*k1 ~ 2 * sqrt(294/85) * N^(1/4)!
    # Check (2 * sqrt(294/85))^(-4) = (85 / (4 * 294))^2 = (85 / 1176)^2 = 7225 / 1382976 = 0.00522424!
    # Check Windecker for h=4: (4/3) * (1/4)^4 = 1/192 = 0.00520833!
    # Check Windecker for h=5: (4/3)*(8/7)*(1/5)^5 = 32 / (21 * 3125) = 32 / 65625 = 0.00048762!
    # Check Kohonen + Windecker for h=5: (4/3)*(170/147)*(1/5)^5 = 680 / (441 * 3125) = 136 / 275625 = 0.00049342!
    # Check Windecker for h=6: (4/3)^2 * (1/6)^6 = 16 / (9 * 46656) = 1 / 26244 = 0.00003810!
    ps_prev = {
        3: ("Windecker (4/81)", 4 / 81),
        4: ("Kohonen^2 (7225/1382976)", 7225 / 1382976),
        5: ("Windecker+Kohonen (136/275625)", 136 / 275625),
        6: ("Windecker (1/26244)", 1 / 26244),
    }
    for h_prev, w, W, _ in seeds:
        h = h_prev + 1
        s = len(W)
        gamma = s / (w ** (1.0 / h_prev))
        # Optimal base-b scaling beta_* = ((h-1)/gamma)^((h-1)/h) gives exact rational bound:
        #   n(h,k)/k^h >= (h-1)^(h-1) / h^h * (w / s^(h-1))
        #   F_h(n)/n^(1/h) <= h * (gamma / (h-1))^((h-1)/h)
        opt_n_frac = Fraction((h_prev ** h_prev) * w, (h ** h) * (s ** h_prev))
        n_coeff = float(opt_n_frac)
        c_bar_root = h * ((gamma / h_prev) ** (h_prev / h))
        assert abs(c_bar_root ** (-h) - n_coeff) < 1e-12
        prev_name, prev_n = ps_prev[h]
        prev_root = prev_n ** (-1.0 / h)
        assert n_coeff > prev_n
        print(
            f"  h={h}: F_{h}(n)/n^(1/{h}) <= {c_bar_root:.6f} (prev {prev_name}: {prev_root:.6f}) | "
            f"n({h},k)/k^{h} >= {opt_n_frac} ({n_coeff:.6f}, prev: {prev_n:.6f}, +{(n_coeff/prev_n - 1)*100:.1f}%)"
        )

    print("\n  --- Table 1 (Manuscript): Explicit Closed-Form Asymptotic Bound (Theorems 1.1 & 1.2) ---")
    for h in [10, 20, 50, 100, 500, 1000]:
        s = h * h + 2 * h - 3
        w_exact = math.comb(h * h, h - 1) // h
        logw = math.log(w_exact)
        exact_ratio = (s * math.exp(-logw / h)) / h
        closed_bound = (1.0 + 2.0 / h) * ((2.0 * h * h) ** (1.0 / h)) * math.exp(math.lgamma(h + 1) / h) / h
        stirling = math.exp(math.lgamma(h + 1) / h) / h
        assert exact_ratio <= closed_bound
        print(
            f"  h={h:4d}: Stirling (h!)^(1/h)/h = {stirling:.6f} | "
            f"Two-stage exact = {exact_ratio:.6f} | "
            f"Closed bound = {closed_bound:.6f} (target 1/e = {1/math.e:.6f})"
        )


if __name__ == "__main__":
    verify_cyclotomic_units()
    verify_vandermonde_unimodularity()
    verify_carry_reduction()
    verify_crt_amplification()
    verify_nonneg_transfer()
    verify_two_stage_bounds()
    verify_record_seeds_and_tables()
    print("\nALL 7 VERIFICATION SUITES PASSED WITH ZERO ERRORS!")

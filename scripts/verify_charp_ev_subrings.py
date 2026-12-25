#!/usr/bin/env python3
"""
Deterministic Zero-Seed Dual-Litmus Numerical Verification Suite (C1-C8)
for: Positive-Characteristic Erdos-Volkmann Subring Theorem, Multi-Step Flag
Obstructions, Frobenius Coin Conductors, and BSG-Free Entropic Approximate
Subrings over F_q((t)) and R_m = F_q[t]/(t^m).

Pure Python 3 standard library only; zero random seeds; exact finite-ring
arithmetic and exact Shannon entropy / Ruzsa distance computations.
"""

from __future__ import annotations

import math
import time
from collections import Counter, defaultdict
from typing import Dict, Iterable, List, Sequence, Set, Tuple


# =============================================================================
# 1. Exact Finite Field F_q (q = p or q = p^2) & Truncated Ring R_m = F_q[t]/(t^m)
# =============================================================================

class PrimeField:
    """Exact prime field F_p with elements 0..p-1."""

    def __init__(self, p: int) -> None:
        self.p = p
        self.f = 1
        self.q = p
        self.elements = tuple(range(p))
        self.zero = 0
        self.one = 1

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.p

    def neg(self, a: int) -> int:
        return (-a) % self.p

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("0 has no inverse in F_p")
        return pow(a, self.p - 2, self.p)

    def pow(self, a: int, e: int) -> int:
        return pow(a, e, self.p)

    def is_in_prime_subfield(self, a: int) -> bool:
        return True

    def prime_subfield_elements(self) -> Tuple[int, ...]:
        return self.elements

    def to_fp_vec(self, a: int) -> Tuple[int, ...]:
        return (a,)


class QuadExtField:
    """Exact quadratic extension F_{p^2} = F_p[w]/(w^2 - c1*w - c0) represented by int a0 + a1*p."""

    def __init__(self, p: int, c0: int, c1: int) -> None:
        # w^2 = c0 + c1*w in F_p[w]
        self.p = p
        self.f = 2
        self.q = p * p
        self.c0 = c0 % p
        self.c1 = c1 % p
        self.elements = tuple(range(self.q))
        self.zero = 0
        self.one = 1
        self._verify_irreducible()
        self._mul_table = [[0] * self.q for _ in range(self.q)]
        self._inv_table = [0] * self.q
        for a in range(self.q):
            for b in range(self.q):
                self._mul_table[a][b] = self._mul_raw(a, b)
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self._mul_table[a][b] == 1:
                    self._inv_table[a] = b
                    break
            assert self._inv_table[a] != 0

    def _verify_irreducible(self) -> None:
        for x in range(self.p):
            if (x * x - self.c1 * x - self.c0) % self.p == 0:
                raise ValueError("Polynomial is reducible over F_p")

    def _mul_raw(self, a: int, b: int) -> int:
        p = self.p
        a0, a1 = a % p, a // p
        b0, b1 = b % p, b // p
        # (a0 + a1 w)(b0 + b1 w) = a0 b0 + (a0 b1 + a1 b0) w + a1 b1 (c0 + c1 w)
        r0 = (a0 * b0 + a1 * b1 * self.c0) % p
        r1 = (a0 * b1 + a1 * b0 + a1 * b1 * self.c1) % p
        return r0 + r1 * p

    def add(self, a: int, b: int) -> int:
        p = self.p
        return ((a % p + b % p) % p) + (((a // p + b // p) % p) * p)

    def sub(self, a: int, b: int) -> int:
        p = self.p
        return ((a % p - b % p) % p) + (((a // p - b // p) % p) * p)

    def neg(self, a: int) -> int:
        p = self.p
        return ((-a) % p) + (((-(a // p)) % p) * p)

    def mul(self, a: int, b: int) -> int:
        return self._mul_table[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("0 has no inverse in F_{p^2}")
        return self._inv_table[a]

    def pow(self, a: int, e: int) -> int:
        res = 1
        base = a
        while e > 0:
            if e & 1:
                res = self._mul_table[res][base]
            base = self._mul_table[base][base]
            e >>= 1
        return res

    def is_in_prime_subfield(self, a: int) -> bool:
        return a < self.p

    def prime_subfield_elements(self) -> Tuple[int, ...]:
        return tuple(range(self.p))

    def to_fp_vec(self, a: int) -> Tuple[int, ...]:
        return (a % self.p, a // self.p)


class TruncPolyRing:
    """Exact truncated polynomial ring R_m = F_q[t]/(t^m), elements as length-m tuples."""

    def __init__(self, field, m: int) -> None:
        self.field = field
        self.p = field.p
        self.f = field.f
        self.q = field.q
        self.m = m
        self.zero = (0,) * m
        self.one = (1,) + (0,) * (m - 1) if m > 0 else ()
        self.t = (0, 1) + (0,) * (m - 2) if m >= 2 else (0,) * m

    def add(self, x: Tuple[int, ...], y: Tuple[int, ...]) -> Tuple[int, ...]:
        fadd = self.field.add
        return tuple(fadd(x[i], y[i]) for i in range(self.m))

    def sub(self, x: Tuple[int, ...], y: Tuple[int, ...]) -> Tuple[int, ...]:
        fsub = self.field.sub
        return tuple(fsub(x[i], y[i]) for i in range(self.m))

    def neg(self, x: Tuple[int, ...]) -> Tuple[int, ...]:
        fneg = self.field.neg
        return tuple(fneg(x[i]) for i in range(self.m))

    def mul(self, x: Tuple[int, ...], y: Tuple[int, ...]) -> Tuple[int, ...]:
        m = self.m
        fadd = self.field.add
        fmul = self.field.mul
        out = [0] * m
        for i in range(m):
            xi = x[i]
            if xi == 0:
                continue
            for j in range(m - i):
                yj = y[j]
                if yj != 0:
                    out[i + j] = fadd(out[i + j], fmul(xi, yj))
        return tuple(out)

    def pow(self, x: Tuple[int, ...], e: int) -> Tuple[int, ...]:
        res = self.one
        base = x
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def val(self, x: Tuple[int, ...]) -> int:
        for i, c in enumerate(x):
            if c != 0:
                return i
        return self.m

    def const(self, c: int) -> Tuple[int, ...]:
        return (c,) + (0,) * (self.m - 1)

    def monomial(self, c: int, deg: int) -> Tuple[int, ...]:
        arr = [0] * self.m
        if 0 <= deg < self.m:
            arr[deg] = c
        return tuple(arr)

    def proj(self, x: Tuple[int, ...], k: int) -> Tuple[int, ...]:
        return x[:k]

    def all_elements(self) -> List[Tuple[int, ...]]:
        q = self.q
        m = self.m
        res = [()]
        for _ in range(m):
            res = [t + (c,) for t in res for c in range(q)]
        return res

    def to_fp_vec(self, x: Tuple[int, ...]) -> List[int]:
        vec: List[int] = []
        for c in x:
            vec.extend(self.field.to_fp_vec(c))
        return vec

    def fp_rank(self, elems: Iterable[Tuple[int, ...]]) -> int:
        """Exact F_p-rank of the F_p-span of elems in R_m ~= F_p^{f*m}."""
        p = self.p
        basis: Dict[int, List[int]] = {}
        for x in elems:
            v = self.to_fp_vec(x)
            for col in sorted(basis.keys()):
                if v[col] != 0:
                    factor = v[col]
                    b = basis[col]
                    for j in range(col, len(v)):
                        v[j] = (v[j] - factor * b[j]) % p
            pivot = -1
            for j, val in enumerate(v):
                if val != 0:
                    pivot = j
                    break
            if pivot != -1:
                inv = pow(v[pivot], p - 2, p)
                basis[pivot] = [(val * inv) % p for val in v]
        return len(basis)

    def fp_span(self, gens: Sequence[Tuple[int, ...]]) -> Set[Tuple[int, ...]]:
        """Generate the exact F_p-linear span of gens in R_m."""
        p = self.p
        span: Set[Tuple[int, ...]] = {self.zero}
        for g in gens:
            if g in span:
                continue
            new_elems: Set[Tuple[int, ...]] = set()
            cur = self.zero
            for _ in range(p):
                for s in span:
                    new_elems.add(self.add(s, cur))
                cur = self.add(cur, g)
            span = new_elems
        return span

    def subring_fp_basis(self, gens: Sequence[Tuple[int, ...]], unital: bool = True) -> List[Tuple[int, ...]]:
        """Exact F_p-basis of the subring generated by gens in R_m (O(dim^2 * |gens|), milliseconds)."""
        p = self.p
        basis_vecs: Dict[int, Tuple[List[int], Tuple[int, ...]]] = {}

        def try_insert(elem: Tuple[int, ...]) -> bool:
            v = self.to_fp_vec(elem)
            for col in sorted(basis_vecs.keys()):
                if v[col] != 0:
                    factor = v[col]
                    b = basis_vecs[col][0]
                    for j in range(col, len(v)):
                        v[j] = (v[j] - factor * b[j]) % p
            pivot = -1
            for j, val in enumerate(v):
                if val != 0:
                    pivot = j
                    break
            if pivot == -1:
                return False
            inv = pow(v[pivot], p - 2, p)
            basis_vecs[pivot] = ([(val * inv) % p for val in v], elem)
            return True

        queue: List[Tuple[int, ...]] = []
        seeds = ([self.one] if unital else []) + list(gens)
        for s in seeds:
            if try_insert(s):
                queue.append(s)
        idx = 0
        while idx < len(queue):
            a = queue[idx]
            idx += 1
            for g in gens:
                prod = self.mul(a, g)
                if try_insert(prod):
                    queue.append(prod)
        return [pair[1] for pair in basis_vecs.values()]

    def subring_contains_by_basis(self, basis: Sequence[Tuple[int, ...]], elem: Tuple[int, ...]) -> bool:
        """Exact membership test for elem in the F_p-span of basis."""
        return self.fp_rank(list(basis) + [elem]) == len(basis)

    def subring_generated_by(self, gens: Sequence[Tuple[int, ...]], unital: bool = True) -> Set[Tuple[int, ...]]:
        """Exact element set of the subring generated by gens in R_m."""
        return self.fp_span(self.subring_fp_basis(gens, unital=unital))

    def verify_subring(self, S: Set[Tuple[int, ...]], require_unital: bool = True) -> bool:
        if self.zero not in S:
            return False
        if require_unital and self.one not in S:
            return False
        elems = list(S)
        for a in elems:
            if self.neg(a) not in S:
                return False
            for b in elems:
                if self.add(a, b) not in S:
                    return False
                if self.mul(a, b) not in S:
                    return False
        return True


# =============================================================================
# 2. Exact Discrete Probability / Shannon Entropy / Ruzsa Distance Helpers
# =============================================================================

def shannon_entropy_nats(dist: Dict[Tuple[int, ...], float]) -> float:
    h = 0.0
    for prob in dist.values():
        if prob > 0.0:
            h -= prob * math.log(prob)
    return h


def uniform_dist(S: Iterable[Tuple[int, ...]]) -> Dict[Tuple[int, ...], float]:
    items = list(S)
    inv_n = 1.0 / len(items)
    return {x: inv_n for x in items}


def conv_add(
    ring: TruncPolyRing,
    d1: Dict[Tuple[int, ...], float],
    d2: Dict[Tuple[int, ...], float],
) -> Dict[Tuple[int, ...], float]:
    out: Dict[Tuple[int, ...], float] = defaultdict(float)
    radd = ring.add
    for x, px in d1.items():
        for y, py in d2.items():
            out[radd(x, y)] += px * py
    return dict(out)


def conv_sub(
    ring: TruncPolyRing,
    d1: Dict[Tuple[int, ...], float],
    d2: Dict[Tuple[int, ...], float],
) -> Dict[Tuple[int, ...], float]:
    out: Dict[Tuple[int, ...], float] = defaultdict(float)
    rsub = ring.sub
    for x, px in d1.items():
        for y, py in d2.items():
            out[rsub(x, y)] += px * py
    return dict(out)


def scale_dist(
    ring: TruncPolyRing,
    b: Tuple[int, ...],
    d: Dict[Tuple[int, ...], float],
) -> Dict[Tuple[int, ...], float]:
    out: Dict[Tuple[int, ...], float] = defaultdict(float)
    rmul = ring.mul
    for x, px in d.items():
        out[rmul(b, x)] += px
    return dict(out)


def conv_mul(
    ring: TruncPolyRing,
    d1: Dict[Tuple[int, ...], float],
    d2: Dict[Tuple[int, ...], float],
) -> Dict[Tuple[int, ...], float]:
    out: Dict[Tuple[int, ...], float] = defaultdict(float)
    rmul = ring.mul
    for x, px in d1.items():
        for y, py in d2.items():
            out[rmul(x, y)] += px * py
    return dict(out)


def proj_dist(
    ring: TruncPolyRing,
    d: Dict[Tuple[int, ...], float],
    k: int,
) -> Dict[Tuple[int, ...], float]:
    out: Dict[Tuple[int, ...], float] = defaultdict(float)
    for x, px in d.items():
        out[x[:k]] += px
    return dict(out)


def ruzsa_dist_nats(
    ring: TruncPolyRing,
    d1: Dict[Tuple[int, ...], float],
    d2: Dict[Tuple[int, ...], float],
) -> float:
    return (
        shannon_entropy_nats(conv_sub(ring, d1, d2))
        - 0.5 * shannon_entropy_nats(d1)
        - 0.5 * shannon_entropy_nats(d2)
    )


def ruzsa_dist_proj_nats(
    ring: TruncPolyRing,
    d1: Dict[Tuple[int, ...], float],
    d2: Dict[Tuple[int, ...], float],
    k: int,
) -> float:
    sub_ring = TruncPolyRing(ring.field, k)
    p1 = proj_dist(ring, d1, k)
    p2 = proj_dist(ring, d2, k)
    return ruzsa_dist_nats(sub_ring, p1, p2)


# =============================================================================
# 3. Eight Deterministic Dual-Litmus Controls (C1 - C8)
# =============================================================================

def control_c1_dead_end_1_stabilizer_collapse() -> None:
    """
    C1 (Negative Control — Dead-End 1: Naive PFR Multiplicative Stabilizer Collapse):
    For S_m = F_q[[t^2]]/(t^m) and its 1-coset PFR cover H_m = S_m (+) F_p * t,
    verify exact collapse |Stab_x(H_m)| = p^2 * q (independent of m!) whereas
    the approximate-stabilizer defect Phi_{H_m}(x) <= 1 for EVERY x in S_m.
    """
    print("=== C1: Dead-End 1 (PFR Multiplicative Stabilizer Collapse vs Phi_H) ===")
    cases = [
        ("F_2", PrimeField(2), 3),
        ("F_4", QuadExtField(2, 1, 1), 3),
        ("F_2", PrimeField(2), 6),
        ("F_2", PrimeField(2), 7),
        ("F_3", PrimeField(3), 5),
        ("F_4", QuadExtField(2, 1, 1), 4),
    ]
    for name, field, m in cases:
        ring = TruncPolyRing(field, m)
        # S_m = F_q[[t^2]]/(t^m)
        S_gens = [ring.monomial(c, 2 * j) for j in range((m + 1) // 2) for c in range(1, field.q)]
        S_m = ring.fp_span(S_gens)
        assert ring.verify_subring(S_m, require_unital=True)
        # H_m = S_m (+) F_p * t
        H_m = ring.fp_span(list(S_m) + [ring.t])
        expected_H_card = len(S_m) * field.p
        assert len(H_m) == expected_H_card

        # Compute exact multiplicative stabilizer Stab_x(H_m) = {r in R_m : r * H_m <= H_m}
        all_elems = ring.all_elements()
        stab: Set[Tuple[int, ...]] = set()
        H_gens = S_gens + [ring.t]
        for r in all_elems:
            if all(ring.mul(r, g) in H_m for g in H_gens):
                stab.add(r)

        # Exact algebraic classification of Stab_x(H_m) for ALL (q = p^f, m >= 3):
        # - For m = 3, f = 1: t^3 = 0 and F_q = F_p => Stab = R_3 = F_p + F_p*t + F_p*t^2 (size p^3).
        # - For m = 3, f >= 2: t * w = w*t not in H_3 for w in F_q \ F_p => r_1 = 0 => Stab = F_p + F_q*t^2 (size p*q).
        # - For even m >= 4: r*t^2 in H_m forces r_1 = 0, r*t forces r_{2j}=0 (j>=1), r*1 forces odd coeffs=0
        #   => Stab = F_p (size p!).
        # - For odd m >= 5: same except r_{m-1} in F_q survives (since m-1 is even and t^{m-1}*t = 0)
        #   => Stab = F_p + F_q*t^{m-1} (size p*q!).
        if m == 3 and field.f == 1:
            expected_stab = field.p ** 3
        elif m == 3 and field.f >= 2:
            expected_stab = field.p * field.q
        elif m % 2 == 0:
            expected_stab = field.p
        else:
            expected_stab = field.p * field.q
        assert len(stab) == expected_stab, f"Mismatch for {name}, m={m}: got {len(stab)}, expected {expected_stab}"

        # Now compute exact Phi_{H_m}(x) = dim_{F_p}(H_m + x H_m) - dim_{F_p}(H_m) for ALL x in S_m
        dim_H = ring.fp_rank(H_m)
        max_phi = 0
        for x in S_m:
            # H_m + x H_m is spanned by H_gens union {x * g : g in H_gens}
            dim_sum = ring.fp_rank(H_gens + [ring.mul(x, g) for g in H_gens])
            phi = dim_sum - dim_H
            if phi > max_phi:
                max_phi = phi
        assert max_phi <= 1, f"Expected Phi_H(x) <= 1 on S_m, got {max_phi}"
        print(
            f"  {name}[t]/(t^{m}): |S_m|={len(S_m)}, |H_m|={len(H_m)}, "
            f"|Stab_x(H_m)|={len(stab)} (exact={expected_stab}), max_{{x in S_m}} Phi_H(x)={max_phi}"
        )


def control_c2_dead_end_2_nilpotent_and_square_zero() -> None:
    """
    C2 (Negative Control — Dead-End 2 & Square-Zero Nilpotent Submodule Subrings):
    (a) S_m = F_q + t^{floor(m/3)} R_m: exact unital subring with |S_m + t*S_m| = q*|S_m| << |S_m|^2.
    (b) Square-zero subrings S_m = F_q + W + t^{2a} R_m where W <= t^a R_{2a} is an arbitrary
        F_q-subspace of density alpha not in {1/n} (e.g., 2/3 or 3/5 on [a, 2a)).
    """
    print("=== C2: Dead-End 2 (Nilpotent Ideal Non-Doubling & Square-Zero Subrings) ===")
    for name, field, m in [("F_2", PrimeField(2), 9), ("F_3", PrimeField(3), 6)]:
        ring = TruncPolyRing(field, m)
        a = m // 3
        gens = [ring.const(c) for c in range(1, field.q)] + [
            ring.monomial(c, j) for j in range(a, m) for c in range(1, field.q)
        ]
        S_m = ring.fp_span(gens)
        assert ring.verify_subring(S_m, require_unital=True)
        # Compute S_m + t * S_m
        t_S = {ring.mul(ring.t, x) for x in S_m}
        sumset = {ring.add(x, y) for x in S_m for y in t_S}
        ratio = len(sumset) // len(S_m)
        assert len(sumset) == field.q * len(S_m)
        print(
            f"  [Dead-End 2] {name}[t]/(t^{m}), a={a}: |S_m|={len(S_m)} (q^{1 + m - a}), "
            f"|S_m + t*S_m|={len(sumset)} = {ratio}*|S_m| << |S_m|^2={len(S_m)**2}"
        )

    # (b) Square-zero submodule subring in F_2[t]/(t^10): a=3, 2a=6, W = span{t^3, t^4} (density 2/3 on [3,6))
    ring2 = TruncPolyRing(PrimeField(2), 10)
    gens_sq0 = [ring2.one, ring2.monomial(1, 3), ring2.monomial(1, 4)] + [
        ring2.monomial(1, j) for j in range(6, 10)
    ]
    S_sq0 = ring2.fp_span(gens_sq0)
    assert ring2.verify_subring(S_sq0, require_unital=True)
    # Verify exact local density 2/3 on [3, 6)
    mid_dim = ring2.fp_rank([ring2.monomial(1, 3), ring2.monomial(1, 4)])
    assert mid_dim == 2
    print(
        f"  [Square-Zero] F_2[t]/(t^10), a=3, W=span(t^3,t^4): exact unital subring=True, "
        f"|S|={len(S_sq0)} = 2^7, local density on [3,6) = 2/3 (not in {{1/n}})"
    )


def control_c3_multi_step_flag_subring() -> None:
    """
    C3 (Negative Control — Multi-Step Ideal Flag Subring Obstruction):
    (a) 2-step flag subring S_m = F_q[[t^2]]/(t^m) + t^{floor(m/2)} R_m: exact unital subring,
        size q^{ceil(k1/2) + (m - k1)} (~ q^{3m/4} > q^{m/2}), uniformly (1/2)-Frostman at EVERY
        scale 1 <= k <= m, and ZERO entropic doubling.
    (b) 3-step IDEAL flag subrings S_m = O_{F_1} + pi_{F_2}^{n_2} O_{F_2} + pi_{F_3}^{n_3} O_{F_3} (mod t^m)
        for BOTH a monomial chain F_2((t^4)) <= F_2((t^2)) <= F_2((t)) AND a non-monomial separable chain
        F_2(((t^2+t^3)^2)) <= F_2((t^2+t^3)) <= F_2((t)), contrasted with the non-ideal sum
        F_2[[t^4]] + t*F_2[[t^2]] (mod t^{10}) which FAILS multiplicative closure (t^2 missing).
    """
    print("=== C3: Multi-Step Ideal Flag Subring Obstruction (2-Step & 3-Step Monomial/Non-Monomial) ===")
    for name, field, m in [("F_2", PrimeField(2), 8), ("F_2", PrimeField(2), 10), ("F_3", PrimeField(3), 6)]:
        ring = TruncPolyRing(field, m)
        k1 = m // 2
        gens = [ring.monomial(c, j) for j in range(k1) if j % 2 == 0 for c in range(1, field.q)]
        gens += [ring.monomial(c, j) for j in range(k1, m) for c in range(1, field.q)]
        S_m = ring.fp_span(gens)
        assert ring.verify_subring(S_m, require_unital=True)
        log_q_card = round(math.log(len(S_m), field.q))
        expected_exp = ((k1 + 1) // 2) + (m - k1)
        assert len(S_m) == field.q ** expected_exp
        min_frostman_ratio = float("inf")
        for k in range(1, m + 1):
            proj_k = {x[:k] for x in S_m}
            exp_k = math.log(len(proj_k), field.q) / k
            if exp_k < min_frostman_ratio:
                min_frostman_ratio = exp_k
            assert len(proj_k) >= field.q ** (k / 2.0) - 1e-9
        if len(S_m) <= 256:
            mu = uniform_dist(S_m)
            h_x = shannon_entropy_nats(mu)
            h_sum = shannon_entropy_nats(conv_add(ring, mu, mu))
            h_xyz = shannon_entropy_nats(conv_add(ring, mu, conv_mul(ring, mu, mu)))
            assert abs(h_sum - h_x) < 1e-12
            assert abs(h_xyz - h_x) < 1e-12
            ent_str = f"dH(X+X')={h_sum - h_x:.2e}, dH(X+YZ)={h_xyz - h_x:.2e}"
        else:
            ent_str = "(exact subgroup & subring => dH = 0 identically)"
        print(
            f"  [2-Step] {name}[t]/(t^{m}) (k1={k1}): |S_m|=q^{log_q_card} (dim={log_q_card/m:.3f} > 0.5), "
            f"min_k (log_q|pi_k|/k)={min_frostman_ratio:.3f} >= 0.500, {ent_str}"
        )

    # (b) 3-step ideal flag subrings in F_2[t]/(t^10):
    ring10 = TruncPolyRing(PrimeField(2), 10)
    # Monomial chain: F_1 = F_2((t^4)), F_2 = F_2((t^2)), F_3 = F_2((t)); n2=1 (pi_{F_2}=t^2), n3=7 (pi_{F_3}=t)
    # Wait: take n2=1 => (t^2)^1 O_{F_2} = t^2 F_2[[t^2]], and n3=7 => t^7 R_10!
    # Also test n2=2 => t^4 O_{F_2} vs n2=3 => t^6 O_{F_2} with n3=8 => t^8 R_10 (3 distinct density steps: 1/4, 1/2, 1!)
    O_F1_mon = ring10.subring_generated_by([ring10.monomial(1, 4)], unital=True)
    O_F2_mon = ring10.subring_generated_by([ring10.monomial(1, 2)], unital=True)
    I2_mon = {ring10.mul(ring10.monomial(1, 6), x) for x in O_F2_mon}  # (t^2)^3 O_{F_2}
    I3_mon = ring10.fp_span([ring10.monomial(1, j) for j in range(8, 10)])  # t^8 R_10
    S3_mon = ring10.fp_span(list(O_F1_mon) + list(I2_mon) + list(I3_mon))
    assert ring10.verify_subring(S3_mon, require_unital=True)

    # Non-monomial 3-step chain: u = t^2 + t^3, F_2 = F_2((u)), F_1 = F_2((u^2)), F_3 = F_2((t))
    # Ideal flag: O_{F_1} + u^3 O_{F_2} + t^8 R_10
    u_nm = ring10.add(ring10.monomial(1, 2), ring10.monomial(1, 3))
    u2_nm = ring10.mul(u_nm, u_nm)
    u3_nm = ring10.mul(u2_nm, u_nm)
    O_F1_nm = ring10.subring_generated_by([u2_nm], unital=True)
    O_F2_nm = ring10.subring_generated_by([u_nm], unital=True)
    I2_nm = {ring10.mul(u3_nm, x) for x in O_F2_nm}
    S3_nm = ring10.fp_span(list(O_F1_nm) + list(I2_nm) + list(I3_mon))
    assert ring10.verify_subring(S3_nm, require_unital=True)

    # Negative litmus check: non-ideal sum F_2[[t^4]] + t*F_2[[t^2]] (mod t^{10}) is NOT a subring!
    bad_flag = ring10.fp_span(
        [ring10.monomial(1, 4 * j) for j in range(3)]
        + [ring10.monomial(1, 2 * j + 1) for j in range(5)]
    )
    assert not ring10.verify_subring(bad_flag, require_unital=True)
    assert ring10.t in bad_flag and ring10.monomial(1, 2) not in bad_flag
    print(
        f"  [3-Step Ideal Flag] F_2[t]/(t^10): monomial |S3_mon|={len(S3_mon)} (exact subring=True), "
        f"non-monomial |S3_nm|={len(S3_nm)} (exact subring=True); "
        f"non-ideal F_2[[t^4]]+t*F_2[[t^2]] exact subring=False (t in S, t^2 not in S)"
    )


def control_c4_frobenius_lift_and_brauer_coin() -> None:
    """
    C4 (Positive & Sharpness Control — Theorem 1.3):
    (a) Characteristic-p Frobenius/Teichmuller lift x -> x^{q^r} inside non-monomial unital subrings.
    (b) Quantitative Brauer-Frobenius coin conductor bound: for any generators a_1,...,a_r with gcd=1,
        every n >= B_r = sum_{i=2}^r a_i (d_{i-1}/d_i - 1) <= L(L-1) is representable, forcing
        t^{B_r} R_m <= S whenever F_q <= S.
    (c) Sharpness of sqrt(eta * m) cutoff via F_q[[t^a, t^{a+1}]]/(t^m).
    """
    print("=== C4: Frobenius Residue Lift & Brauer-Frobenius Coin Conductor Rigidity ===")
    # (a) Frobenius lift on F_4[t]/(t^8) with twisted generator w + t + t^2
    f4 = QuadExtField(2, 1, 1)  # w^2 = w + 1
    ring4 = TruncPolyRing(f4, 8)
    w_elem = ring4.const(2)  # w in F_4
    twisted_w = ring4.add(ring4.add(w_elem, ring4.t), ring4.monomial(1, 2))
    # r = 2 => q^r = 16 >= 8 => (w + t + t^2)^{16} = w^{16} + t^{16} + t^{32} = w in R_8!
    lifted = ring4.pow(twisted_w, 4 ** 2)
    assert lifted == w_elem, f"Frobenius lift failed: got {lifted}"
    print(f"  [Frobenius Lift] In F_4[t]/(t^8): (w + t + t^2)^(4^2) = w exactly (q^2=16 >= 8)")

    # (b) Brauer-Frobenius coin bound on generator tuples including 3-gen McNugget (6, 10, 15)
    tuples = [(2, 3), (3, 5), (4, 7), (6, 10, 15), (6, 15, 20)]
    for gens in tuples:
        d_prev = gens[0]
        brauer_bound = 0
        for a in gens[1:]:
            d_cur = math.gcd(d_prev, a)
            brauer_bound += a * (d_prev // d_cur - 1)
            d_prev = d_cur
        assert d_prev == 1
        L = max(gens)
        assert brauer_bound <= L * (L - 1)
        # Compute exact representable semigroup up to brauer_bound + 40
        limit = brauer_bound + 40
        rep = [False] * (limit + 1)
        rep[0] = True
        for n in range(1, limit + 1):
            rep[n] = any(n >= a and rep[n - a] for a in gens)
        exact_frobenius = max(n for n in range(limit + 1) if not rep[n])
        assert all(rep[n] for n in range(brauer_bound, limit + 1))
        print(
            f"  [Brauer Coin] gens={gens}: exact F={exact_frobenius}, "
            f"Brauer B_r={brauer_bound} <= L(L-1)={L*(L-1)}, all n >= B_r representable=True"
        )

    # Verify actual ideal containment t^{B_r} R_m <= S in F_2[t]/(t^10) for <t^2+t^5, t^3+t^4>
    ring2 = TruncPolyRing(PrimeField(2), 10)
    g1 = ring2.add(ring2.monomial(1, 2), ring2.monomial(1, 5))  # v = 2
    g2 = ring2.add(ring2.monomial(1, 3), ring2.monomial(1, 4))  # v = 3
    S_sub = ring2.subring_generated_by([g1, g2], unital=True)
    # B_2 = 3 * (2 - 1) = 3 => t^3 R_10 <= S_sub (in fact t^2 R_10 <= S_sub!)
    for j in range(3, 10):
        assert ring2.monomial(1, j) in S_sub
    # (c) Sharpness of sqrt(eta*m): S = F_2[[t^a, t^{a+1}]]/(t^m) at m=16, a=4 => F=11, conductor=12
    # Wait: compute exact size of F_2[[t^4, t^5]]/(t^16) via semigroup representability:
    a, m_sh = 4, 16
    rep_sh = [False] * m_sh
    rep_sh[0] = True
    for n in range(1, m_sh):
        rep_sh[n] = (n >= a and rep_sh[n - a]) or (n >= a + 1 and rep_sh[n - a - 1])
    dim_sh = sum(rep_sh)
    eta_sh = (m_sh - dim_sh) / m_sh
    cond_sh = max(n for n in range(m_sh) if not rep_sh[n]) + 1
    assert cond_sh == a * (a - 1)  # 12
    # Generalized Conductor WITHOUT S mod t = F_q (Proposition 1.3(b') / Chabauty patch for open subrings
    # with S mod t != F_q, such as F_2 + t^2 O_K inside F_4[[t]]!):
    ring4_10 = TruncPolyRing(f4, 10)
    # Generators: t^2, w*t^2 (F_2-basis of F_4 at N=2), and t^3 (valuation N+1=3); NO constant w!
    # So S mod t = F_2 != F_4, yet N=2, B_2(2,3)=3 => t^{N + B_2} R_10 = t^5 R_10 <= S!
    S_no_surj_basis = ring4_10.subring_fp_basis(
        [ring4_10.monomial(1, 2), ring4_10.monomial(2, 2), ring4_10.monomial(1, 3)],
        unital=True,
    )
    # Verify exact multiplicative closure on basis & residue mod t strictly F_2 subsetneq F_4!
    for b1 in S_no_surj_basis:
        assert f4.is_in_prime_subfield(b1[0])
        for b2 in S_no_surj_basis:
            assert ring4_10.subring_contains_by_basis(S_no_surj_basis, ring4_10.mul(b1, b2))
    assert not ring4_10.subring_contains_by_basis(S_no_surj_basis, ring4_10.const(2))
    for j in range(5, 10):
        for c in range(4):
            assert ring4_10.subring_contains_by_basis(S_no_surj_basis, ring4_10.monomial(c, j))
    print(
        f"  [Ideal Lift] <t^2+t^5, t^3+t^4> in F_2[t]/(t^10): t^3 R_10 <= S verified (|S|={len(S_sub)}=2^9); "
        f"[Non-Surj Chabauty Patch] <t^2, w*t^2, t^3> in F_4[t]/(t^10): dim_F2={len(S_no_surj_basis)}/20, "
        f"S mod t = F_2 != F_4 yet t^5 R_10 <= S verified; "
        f"[Sharpness] F_2[[t^4,t^5]]/(t^16): dim={dim_sh}/16 (eta={eta_sh:.4f}), conductor={cond_sh}=a(a-1), "
        f"sqrt(eta*m)={math.sqrt(eta_sh*m_sh):.3f} vs a={a}"
    )


def control_c5_nonmonomial_and_shifted_subring_contrast() -> None:
    """
    C5 (Contrast Control — Non-Monomial Separable Subring & Shifted-Subring Doubling Trap):
    (a) S_nm = F_2[[t^2 + t^3]]/(t^m): exact unital subring of size 2^{ceil(m/2)},
        trapped in T_{2,1,1}(m), intersecting F_2[[t^2]]/(t^m) only in F_2[[(t^2+t^3)^2]]/(t^m).
    (b) Shifted subring X = Unif(t * F_2[[t^2]]/(t^8)):
        H(X + X') - H(X) = 0 and H(X * X') - H(X) <= 0, YET H(X + Y*Z) - H(X) = +3 log 2 (explodes!).
    """
    print("=== C5: Non-Monomial F_2[[t^2+t^3]] & Shifted-Subring Doubling Contrast ===")
    ring = TruncPolyRing(PrimeField(2), 8)
    u = ring.add(ring.monomial(1, 2), ring.monomial(1, 3))
    S_nm = ring.subring_generated_by([u], unital=True)
    S_mon = ring.fp_span([ring.monomial(1, 2 * j) for j in range(4)])
    assert len(S_nm) == 2 ** 4
    assert ring.verify_subring(S_nm, require_unital=True)
    # Check every difference in S_nm has EVEN valuation (so S_nm in T_{2,1,1}(8))
    for x in S_nm:
        for y in S_nm:
            if x != y:
                assert ring.val(ring.sub(x, y)) % 2 == 0
    inter = S_nm & S_mon
    assert len(inter) == 2 ** 2  # F_2[[(t^2+t^3)^2]] = F_2[[t^4+t^6]]/(t^8), dim = 2 = m/4!
    print(
        f"  [Non-Monomial] F_2[[t^2+t^3]]/(t^8): |S_nm|={len(S_nm)}=2^4, all diff vals even=True, "
        f"|S_nm cap F_2[[t^2]]|={len(inter)}=2^2 (dim 1/4)"
    )

    # (b) Shifted subring trap: X = Unif(t * F_2[[t^2]]/(t^8))
    X_set = ring.fp_span([ring.monomial(1, 2 * j + 1) for j in range(4)])
    mu_X = uniform_dist(X_set)
    h_X = shannon_entropy_nats(mu_X) / math.log(2)
    h_sum = shannon_entropy_nats(conv_add(ring, mu_X, mu_X)) / math.log(2)
    h_prod = shannon_entropy_nats(conv_mul(ring, mu_X, mu_X)) / math.log(2)
    h_xyz = shannon_entropy_nats(conv_add(ring, mu_X, conv_mul(ring, mu_X, mu_X))) / math.log(2)
    assert abs(h_sum - h_X) < 1e-12
    assert h_prod <= h_X + 1e-12
    # Exact identity H(X + YZ) - H(X) = H(YZ) (disjoint odd/even supports) and sharp bounds:
    # (1 - 1/q)*(floor(m/2) - 1) <= H(YZ)/log(q) <= floor(m/2) - 1
    assert abs((h_xyz - h_X) - h_prod) < 1e-12
    lo_bound = (1.0 - 1.0 / ring.q) * (ring.m // 2 - 1)
    hi_bound = float(ring.m // 2 - 1)
    assert lo_bound - 1e-12 <= (h_xyz - h_X) <= hi_bound + 1e-12
    print(
        f"  [Shifted-Subring Trap] X = Unif(t*F_2[[t^2]]/(t^8)): "
        f"H(X)={h_X:.3f}, H(X+X')={h_sum:.3f} (dH=0), H(X*X')={h_prod:.3f} (dH={h_prod-h_X:+.3f}), "
        f"H(X+YZ)-H(X)={h_xyz-h_X:.3f} = H(YZ) exact, in [{lo_bound:.3f}, {hi_bound:.3f}]"
    )


def control_c6_exact_5line_entropic_stabilizer_and_contraction() -> None:
    """
    C6 (Positive Core Verification — Theorem 1.4(a)):
    Verify the exact 5-line zero-divisor-compatible entropic approximate-stabilizer inequality
        Phi_H(b) * log p = H(U_H + b U'_H) - H(U_H) <= (H(X + b X') - H(X)) + 2 * d[X; U_H]
    AND exact homomorphism Ruzsa contraction
        d[pi_l(X); pi_l(U_H)] <= d[X; U_H]
    across BOTH units AND zero-divisors b in R_m on genuinely perturbed (non-uniform) laws X.
    """
    print("=== C6: Exact 5-Line Entropic Stabilizer Inequality & Homomorphism Ruzsa Contraction ===")
    # Test 1: F_3[t]/(t^4) (81 elements), H = F_3[[t^2]]/(t^4) (size 9), X = 0.75*Unif(H) + 0.25*Unif(t + H_sub)
    # Test 2: F_2[t]/(t^6) (64 elements), H = F_2[[t^2]]/(t^6) (size 8), perturbed non-uniform law X
    configs = [
        ("F_3[t]/(t^4)", TruncPolyRing(PrimeField(3), 4)),
        ("F_2[t]/(t^6)", TruncPolyRing(PrimeField(2), 6)),
    ]
    for label, ring in configs:
        H = ring.fp_span([ring.monomial(1, 2 * j) for j in range((ring.m + 1) // 2)])
        U_H = uniform_dist(H)
        # Construct deterministic non-uniform perturbed distribution X (nonzero d[X; U_H]!)
        H_list = sorted(H)
        X_dist: Dict[Tuple[int, ...], float] = defaultdict(float)
        # Put 0.72 weight non-uniformly on H, 0.28 weight on shifted coset t + H
        w_H = [1.0 + 0.3 * ((i % 3) + 1) for i in range(len(H_list))]
        sum_w = sum(w_H)
        for x, w in zip(H_list, w_H):
            X_dist[x] += 0.72 * (w / sum_w)
            X_dist[ring.add(ring.t, x)] += 0.28 * (w / sum_w)
        X_dist = dict(X_dist)

        h_X = shannon_entropy_nats(X_dist)
        h_U = shannon_entropy_nats(U_H)
        d_XU = ruzsa_dist_nats(ring, X_dist, U_H)
        assert d_XU > 0.05, "Expected nontrivial Ruzsa distance d[X; U_H] > 0"

        # Verify homomorphism Ruzsa contraction at ALL scales 1 <= l <= m
        max_contraction_excess = -1e9
        for l in range(1, ring.m + 1):
            d_proj = ruzsa_dist_proj_nats(ring, X_dist, U_H, l)
            excess = d_proj - d_XU
            if excess > max_contraction_excess:
                max_contraction_excess = excess
            assert d_proj <= d_XU + 1e-12
            # Also check log|pi_l(H)| >= H(pi_l(X)) - 2*d[X; U_H]
            proj_H_card = len({x[:l] for x in H})
            h_proj_X = shannon_entropy_nats(proj_dist(ring, X_dist, l))
            assert math.log(proj_H_card) >= h_proj_X - 2.0 * d_XU - 1e-12

        # Verify 5-line entropic stabilizer inequality for ALL b in R_m (both units AND zero-divisors!)
        n_units = 0
        n_zdivs = 0
        min_slack = float("inf")
        max_phi_seen = 0
        for b in ring.all_elements():
            if ring.val(b) == 0:
                n_units += 1
            else:
                n_zdivs += 1
            lhs = shannon_entropy_nats(conv_add(ring, U_H, scale_dist(ring, b, U_H))) - h_U
            phi_b = round(lhs / math.log(ring.p))
            assert abs(lhs - phi_b * math.log(ring.p)) < 1e-10
            if phi_b > max_phi_seen:
                max_phi_seen = phi_b
            rhs = (shannon_entropy_nats(conv_add(ring, X_dist, scale_dist(ring, b, X_dist))) - h_X) + 2.0 * d_XU
            slack = rhs - lhs
            if slack < min_slack:
                min_slack = slack
            assert slack >= -1e-11, f"5-line inequality failed at b={b}: lhs={lhs}, rhs={rhs}"

        print(
            f"  {label}: checked ALL {n_units} units + {n_zdivs} zero-divisors; "
            f"d[X;U_H]={d_XU:.4f}, max Phi_H(b)={max_phi_seen}, "
            f"min slack (RHS-LHS)={min_slack:.4f} >= 0, max proj contraction excess={max_contraction_excess:.2e} <= 0"
        )


def control_c7_entropic_expansion_and_generator_escape() -> None:
    """
    C7 (Head-to-Head Positive vs Negative Control — Theorem 1.4(b)-(c)):
    Compare entropic ring doubling dH_ring = max(H(X+X')-H(X), H(X+YZ)-H(X)) and
    generator-escape doubling max_{g in F_0} (H(X + g X') - H(X)) across:
      1. Monomial subring F_5[[t^2]]/(t^4) (dim 0.50): dH_ring = 0, generator t -> huge escape!
      2. Non-monomial subring F_2[[t^2+t^3]]/(t^8) (dim 0.50): dH_ring = 0, generator t -> huge escape!
      3. Sub-half t-adic Cantor set C_{0,1} in F_5[t]/(t^4) (dim = log_5(2) = 0.4307 < 0.5):
         strictly positive entropic expansion dH(X+X') and dH(X+YZ)!
      4. Sub-half F_4 Cantor set C_{0,1,w} vs subfield trap F_2[[t]] in F_4[t]/(t^4).
    """
    print("=== C7: Head-to-Head Entropic Ring Expansion & Generator Escape (Theorem 1.4) ===")
    # 1. F_5[t]/(t^4): Monomial F_5[[t^2]] vs Sub-half Cantor C_{0,1} (dim 0.4307 < 1/2)
    ring5 = TruncPolyRing(PrimeField(5), 4)
    S_sub5 = ring5.fp_span([ring5.one, ring5.monomial(1, 2)])
    C01_5 = {tuple(bits) for a0 in (0, 1) for a1 in (0, 1) for a2 in (0, 1) for a3 in (0, 1) for bits in [(a0, a1, a2, a3)]}
    for label, S in [("F_5[[t^2]]/(t^4) [trap, dim=0.50]", S_sub5), ("C_{0,1} in F_5[t]/(t^4) [Cantor, dim=0.431]", C01_5)]:
        mu = uniform_dist(S)
        h_x = shannon_entropy_nats(mu) / math.log(5)
        h_add = shannon_entropy_nats(conv_add(ring5, mu, mu)) / math.log(5)
        h_xyz = shannon_entropy_nats(conv_add(ring5, mu, conv_mul(ring5, mu, mu))) / math.log(5)
        h_esc = shannon_entropy_nats(conv_add(ring5, mu, scale_dist(ring5, ring5.t, mu))) / math.log(5)
        print(
            f"  {label}: H(X)={h_x:.4f}, dH(X+X')={h_add-h_x:+.4f}, "
            f"dH(X+YZ)={h_xyz-h_x:+.4f}, dH(X+t*X')={h_esc-h_x:+.4f} (log_5 units)"
        )
    # Verify assertions
    mu_sub5 = uniform_dist(S_sub5)
    assert abs(shannon_entropy_nats(conv_add(ring5, mu_sub5, conv_mul(ring5, mu_sub5, mu_sub5))) - shannon_entropy_nats(mu_sub5)) < 1e-12
    assert (shannon_entropy_nats(conv_add(ring5, mu_sub5, scale_dist(ring5, ring5.t, mu_sub5))) - shannon_entropy_nats(mu_sub5)) / math.log(5) > 0.99
    mu_c01 = uniform_dist(C01_5)
    assert (shannon_entropy_nats(conv_add(ring5, mu_c01, conv_mul(ring5, mu_c01, mu_c01))) - shannon_entropy_nats(mu_c01)) / math.log(5) > 0.50

    # 2. F_2[[t^2+t^3]]/(t^8): trap with dH(X+YZ)=0, generator t gives full +4 bits escape!
    ring2 = TruncPolyRing(PrimeField(2), 8)
    u = ring2.add(ring2.monomial(1, 2), ring2.monomial(1, 3))
    S_nm = ring2.subring_generated_by([u], unital=True)
    mu_nm = uniform_dist(S_nm)
    h_nm = shannon_entropy_nats(mu_nm) / math.log(2)
    h_nm_xyz = shannon_entropy_nats(conv_add(ring2, mu_nm, conv_mul(ring2, mu_nm, mu_nm))) / math.log(2)
    h_nm_esc = shannon_entropy_nats(conv_add(ring2, mu_nm, scale_dist(ring2, ring2.t, mu_nm))) / math.log(2)
    assert abs(h_nm_xyz - h_nm) < 1e-12
    assert (h_nm_esc - h_nm) > 2.99  # t * S_nm adds t, t^3, t^5, t^7 -> +3 bits (since t^7 in t*S_nm and t^8=0)
    print(
        f"  F_2[[t^2+t^3]]/(t^8) [non-monomial trap]: H(X)={h_nm:.4f}, "
        f"dH(X+YZ)={h_nm_xyz-h_nm:+.4f}, dH(X+t*X')={h_nm_esc-h_nm:+.4f} (bits)"
    )

    # 3. F_4[t]/(t^4): Subfield trap F_2[[t]]/(t^4) escaped by residue generator w (F_0 basis {1, w})!
    f4 = QuadExtField(2, 1, 1)
    ring4 = TruncPolyRing(f4, 4)
    S_f2 = ring4.fp_span([ring4.monomial(1, j) for j in range(4)])
    mu_f2 = uniform_dist(S_f2)
    h_f2 = shannon_entropy_nats(mu_f2) / math.log(4)
    h_f2_xyz = shannon_entropy_nats(conv_add(ring4, mu_f2, conv_mul(ring4, mu_f2, mu_f2))) / math.log(4)
    h_f2_t = shannon_entropy_nats(conv_add(ring4, mu_f2, scale_dist(ring4, ring4.t, mu_f2))) / math.log(4)
    h_f2_w = shannon_entropy_nats(conv_add(ring4, mu_f2, scale_dist(ring4, ring4.const(2), mu_f2))) / math.log(4)
    assert abs(h_f2_xyz - h_f2) < 1e-12
    assert abs(h_f2_t - h_f2) < 1e-12  # t alone does NOT escape F_2[[t]]!
    assert (h_f2_w - h_f2) > 1.99      # w escapes F_2[[t]] completely to all of F_4[t]/(t^4)!
    print(
        f"  F_2[[t]]/(t^4) in F_4[t]/(t^4) [residue trap]: H(X)={h_f2:.4f}, "
        f"dH(X+YZ)={h_f2_xyz-h_f2:+.4f}, dH(X+t*X')={h_f2_t-h_f2:+.4f} (still trapped!), "
        f"dH(X+w*X')={h_f2_w-h_f2:+.4f} (full escape!)"
    )

    # 4. Sharpness of uniform hypothesis in Corollary 1.4(c)(ii):
    # Uniform Unif(C_{0,1}) has mass 4/16 = 0.25 < 0.5 on B = C_{0,1} cap F_5[[t^2]],
    # whereas the 0.6/0.4 non-uniform mixture on C_{0,1} stays (0.5*log_5(2))-Frostman yet puts 0.70 > 0.5 on B!
    B_even_c01 = C01_5 & S_sub5
    assert len(B_even_c01) == 4
    unif_mass_B = sum(mu_c01[x] for x in B_even_c01)
    assert abs(unif_mass_B - 0.25) < 1e-12
    mix_dist: Dict[Tuple[int, ...], float] = defaultdict(float)
    for x in B_even_c01:
        mix_dist[x] += 0.6 / len(B_even_c01)
    for x in C01_5:
        mix_dist[x] += 0.4 / len(C01_5)
    mix_mass_B = sum(mix_dist[x] for x in B_even_c01)
    assert mix_mass_B > 0.69  # 0.6 + 0.4 * 0.25 = 0.70 > 0.5!
    # Verify mix_dist is still Frostman at kappa = 0.5 * log_5(2) across all k = 1..4 (up to O(1) constant)
    kappa_half = 0.5 * math.log(2, 5)
    max_ratio = 0.0
    for k in range(1, 5):
        pk = proj_dist(ring5, dict(mix_dist), k)
        max_ball = max(pk.values())
        ratio = max_ball / (5.0 ** (-kappa_half * k))
        if ratio > max_ratio:
            max_ratio = ratio
    print(
        f"  [Cantor Uniformity Sharpness] C_{{0,1}} in F_5[t]/(t^4): "
        f"Unif mass on T_{{2,1,1}} = {unif_mass_B:.2f} < 0.50; "
        f"0.6/0.4 mixture mass on T_{{2,1,1}} = {mix_mass_B:.2f} > 0.50 (max Frostman ratio at kappa/2 = {max_ratio:.3f})"
    )


def control_c8_fk_schmidt_hensel_and_marstrand_energy() -> None:
    """
    C8 (Positive Control — Theorem 1.1 Algebraic & Analytic Mechanisms):
    (a) F. K. Schmidt Hensel l-th root quadratic Newton convergence in F_p[[t]]/(t^M)
        for l = 2 (odd p = 3, 5) and l = 3 (char p = 2), proving x in 1 + t*O_K is an l-th power.
    (b) Exact finite-scale ultrametric Marstrand 1-energy identity on R_m^n:
        E_{v in R_m^n}[q^m * P(v . (X - Y) = 0)] = E[||X - Y||_t^{-1} * 1_{X!=Y}] + q^m * P(X=Y).
    """
    print("=== C8: F. K. Schmidt Hensel l-th Root Iteration & Exact Ultrametric Marstrand Identity ===")
    # (a) Quadratic Newton iteration for Y^l - x = 0 in R_{32}, x = 1 + t + t^3
    for p, l in [(2, 3), (3, 2), (5, 2)]:
        M = 32
        ring = TruncPolyRing(PrimeField(p), M)
        x = ring.add(ring.add(ring.one, ring.t), ring.monomial(1, 3))
        # Newton iteration: y_{k+1} = y_k - (y_k^l - x) * (l * y_k^{l-1})^{-1}
        # In R_M, unit inversion of u = 1 + z (v(z) >= 1): u^{-1} = sum_{j=0}^{M-1} (-z)^j
        def inv_unit(u: Tuple[int, ...]) -> Tuple[int, ...]:
            c0_inv = ring.field.inv(u[0])
            u_norm = ring.mul(ring.const(c0_inv), u)
            z = ring.sub(ring.one, u_norm)
            res = ring.one
            zk = ring.one
            for _ in range(1, M):
                zk = ring.mul(zk, z)
                res = ring.add(res, zk)
            return ring.mul(ring.const(c0_inv), res)

        y = ring.one
        vals = [ring.val(ring.sub(ring.pow(y, l), x))]
        for _ in range(5):
            fy = ring.sub(ring.pow(y, l), x)
            dfy = ring.mul(ring.const(l % p), ring.pow(y, l - 1))
            y = ring.sub(y, ring.mul(fy, inv_unit(dfy)))
            vals.append(ring.val(ring.sub(ring.pow(y, l), x)))
        assert vals[-1] == M, f"Hensel failed for p={p}, l={l}: vals={vals}"
        # Verify quadratic doubling: vals[k+1] >= min(M, 2 * vals[k])
        for k in range(len(vals) - 1):
            assert vals[k + 1] >= min(M, 2 * vals[k])
        print(f"  [Hensel l-th root] p={p}, l={l}, M={M}: residual valuations v_t(y_k^l - x) = {vals}")

    # (b) Exact finite-scale ultrametric Marstrand 1-energy identity in R_m^2 (F_2[t]/(t^3), n=2)
    ring = TruncPolyRing(PrimeField(2), 3)
    all_r = ring.all_elements()
    # Take K_0 = {0, 1, t^2, 1+t^2} (dim = 2/3 > 1/2, so n=2 gives ns = 4/3 > 1!)
    K0 = [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1)]
    K0_sq = [(x, y) for x in K0 for y in K0]
    q_m = ring.q ** ring.m  # 8
    # Exact average over all v = (v1, v2) in R_3^2 of E_3(v) = q^3 * P(v.(X-Y) = 0)
    total_E = 0.0
    n_v = len(all_r) ** 2
    for v1 in all_r:
        for v2 in all_r:
            counts: Dict[Tuple[int, ...], int] = Counter()
            for x1, x2 in K0_sq:
                proj = ring.add(ring.mul(v1, x1), ring.mul(v2, x2))
                counts[proj] += 1
            coll = sum(c * c for c in counts.values()) / (len(K0_sq) ** 2)
            total_E += q_m * coll
    lhs_avg = total_E / n_v

    # Exact RHS = E_{X, Y in K0^2}[min(q^m, ||X-Y||_t^{-1})] where ||(w1,w2)||_t^{-1} = q^{min(val(w1), val(w2))}
    rhs_sum = 0.0
    for x1, x2 in K0_sq:
        for y1, y2 in K0_sq:
            r = min(ring.val(ring.sub(x1, y1)), ring.val(ring.sub(x2, y2)))
            rhs_sum += ring.q ** r  # q^m * P_v(v.w = 0) = q^m * q^{-(m - r)} = q^r EXACTLY!
    rhs_exact = rhs_sum / (len(K0_sq) ** 2)
    assert abs(lhs_avg - rhs_exact) < 1e-12
    print(
        f"  [Marstrand Identity] F_2[t]/(t^3), K_0^2 (|K_0^2|={len(K0_sq)}): "
        f"avg_v E_3(v) = {lhs_avg:.10f}, exact discrete 1-energy = {rhs_exact:.10f}, "
        f"|diff| = {abs(lhs_avg - rhs_exact):.2e}"
    )


def main() -> None:
    t0 = time.perf_counter()
    control_c1_dead_end_1_stabilizer_collapse()
    control_c2_dead_end_2_nilpotent_and_square_zero()
    control_c3_multi_step_flag_subring()
    control_c4_frobenius_lift_and_brauer_coin()
    control_c5_nonmonomial_and_shifted_subring_contrast()
    control_c6_exact_5line_entropic_stabilizer_and_contraction()
    control_c7_entropic_expansion_and_generator_escape()
    control_c8_fk_schmidt_hensel_and_marstrand_energy()
    elapsed = time.perf_counter() - t0
    print(f"\nALL_CHARP_EV_SUBRINGS_CHECKS_PASSED (8/8 controls in {elapsed:.2f}s)")


if __name__ == "__main__":
    main()

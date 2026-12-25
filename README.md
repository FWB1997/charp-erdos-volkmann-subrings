# The Positive-Characteristic Erdős–Volkmann Subring Theorem, Multi-Step Flag Obstructions, and BSG-Free Entropic Approximate Subrings over $\mathbb{F}_q((t))$

> **AI Attribution & Transparency Notice:** The mathematical proof development, Lean 4.36.0 formalization (`CharpEVSubrings`), deterministic finite-ring verification suite (`C1`-`C8`), and manuscript drafting in this repository were developed with substantial AI assistance under the direction, methodological governance, and adversarial review protocol of `FWB1997`. Every Tier 1 theorem is independently certified by the Lean 4.36.0 kernel (`0` errors, `0` warnings, `0` `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only), and all Tier 2 analytic/Galois boundaries are stated explicitly in Section 5 (Table 2).

A self-contained AMS-LaTeX manuscript ([`paper/main.tex`](paper/main.tex)), synchronized Markdown companion ([`paper/charp_erdos_volkmann_subrings.md`](paper/charp_erdos_volkmann_subrings.md)), Lean 4.36.0 formalization ([`lean/`](lean/)), and deterministic Python 3 standard-library verification suite ([`scripts/verify_charp_ev_subrings.py`](scripts/verify_charp_ev_subrings.py)) resolving the positive-characteristic Erdős–Volkmann subring classification over $K = \mathbb{F}_q((t))$ ($q = p^f$, every prime $p \ge 2$) and establishing a sharp finite-scale obstruction atlas and BSG-free entropic approximate-subring classification over $R_m = \mathbb{F}_q[t]/(t^m)$.

---

## Core Results (`paper/main.tex`)

### 1. Theorem 1.1 — Analytic Subring Rigidity in $\mathbb{F}_q((t))$

- *(a) Unconditional finite-index subfield closedness (after F. K. Schmidt 1933):* With zero measurability hypothesis, every subfield $F \subseteq K = \mathbb{F}_q((t))$ of finite index $[K : F] < \infty$ is closed in $K$ (proved via purely inseparable collapse $K^{p^r} = \mathbb{F}_q((t^{p^r})) \subseteq F_{\mathrm{sep}}$ and F. K. Schmidt's valuation rigidity via Weak Approximation and quadratic Hensel $\ell$-th roots for prime $\ell \neq p$).
- *(b) Complete dichotomy:* Every analytic subring $R \subseteq K$ (not assumed unital or bounded) either has $\dim_{\mathrm{H}}(R) = 0$ (where $\overline{\mathrm{Frac}(R)}$ may still equal $K$, witnessed by $\mathbb{F}_q[t]$ and an explicit uncountable $\dim_{\mathrm{H}} = 0$ sparse-gap $F_\sigma$ subring $R_{\mathrm{gap}}$) or has $\dim_{\mathrm{H}}(R) > 0$, in which case $F := \mathrm{Frac}(R)$ is automatically a closed subfield of finite index $[K : F] = (f/e) d < \infty$ ($e \mid f$, $d \ge 1$), $R$ is open (hence automatically closed) in $F$ (either $R = F$ when unbounded, or $\varpi_F^N \mathcal{O}_F \subseteq R \subseteq \mathcal{O}_F$), and

```math
\dim_{\mathrm{H}}(R) = \dim_{\mathrm{H}}(F) = \dim_{\mathrm{H}}\bigl(\overline{\mathrm{Frac}(R)}\bigr) = \frac{1}{[K : F]} = \frac{e}{fd} \in \left\{\frac{1}{n} : n \in \mathbb{Z}_{\ge 1}\right\}.
```

- More generally, the same open-subring conclusion holds for any universally measurable subring $R \subseteq K$ of positive Frostman capacity (Remark 2.4). Section 2 also gives a self-contained 6-line closed-subring classification Lemma 2.3 (zero external companion-preprint dependency) and Remark 2.5 on the alternative Edgar–Miller / Lusin–Sierpiński / Pettis route. Note that Theorem 1.1 and Theorem 1.4 are technically independent and linked conceptually by the finite-scale phase transition of Propositions 1.2 and 1.3.

### 2. Proposition 1.2 — Finite-Scale Obstruction Atlas over $R_m = \mathbb{F}_q[t]/(t^m)$

- *(a) Ascending ideal-flag subrings & non-ideal failure:* For any ascending chain of closed subfields $F_1 \subseteq \dots \subseteq F_r \subseteq K$ and integers $n_j \ge 0$, the sum $\sum_{j=1}^r \varpi_{F_j}^{n_j} \mathcal{O}_{F_j} \pmod{t^m}$ is an exact subring of $R_m$ (unital whenever $n_1 = 0$). In particular, $S_{\mathrm{flag}}(m) = \mathbb{F}_q[[t^2]]/(t^m) + t^{\lfloor m/2 \rfloor} R_m$ has cardinality $q^{\lceil \lfloor m/2 \rfloor/2 \rceil + m - \lfloor m/2 \rfloor}$ (asymptotic dimension $3/4 > 1/2$), is uniformly $(1/2)$-Frostman across every scale $1 \le k \le m$, and is closed under addition and multiplication ($H(X+X') - H(X) = H(X+YZ) - H(X) = 0$). Dropping the ideal condition fails: $\mathbb{F}_q[[t^4]] + t\mathbb{F}_q[[t^2]] \pmod{t^{10}}$ contains $t$ but omits $t^2$.
- *(b) Square-zero submodule subrings & nilpotent non-doubling:* For any $a \ge 1$ ($2a \le m$) and any $\mathbb{F}_q$-subspace $W \le t^a R_{2a}$, the set $\mathbb{F}_q + W + t^{2a} R_m$ is an exact unital subring with arbitrary local density $\alpha \in [0, 1]$; and for $m \ge 6$, $S_m = \mathbb{F}_q + t^{\lfloor m/3 \rfloor} R_m$ satisfies $|S_m + t S_m| = q |S_m| \ll |S_m|^2$.
- *(c) Exact four-way PFR multiplicative stabilizer collapse:* For $H_m = \mathbb{F}_q[[t^2]]/(t^m) \oplus \mathbb{F}_p \cdot t$ ($m \ge 3$), the exact stabilizer size $|\mathrm{Stab}_\times(H_m)|$ equals $p^3$ ($m = 3, f = 1$), $p q$ ($m = 3, f \ge 2$), $p$ (even $m \ge 4$), and $p q$ (odd $m \ge 5$), whereas the approximate-stabilizer defect satisfies $\Phi_{H_m}(x) \le 1$ for all $x \in \mathbb{F}_q[[t^2]]/(t^m)$.
- *(d) Non-monomial separable subrings & shifted-subring doubling contrast:* The ring $\mathbb{F}_2[[t^2+t^3]]/(t^m)$ has cardinality $2^{\lceil m/2 \rceil}$, every nonzero element has even valuation, and for $m \ge 4$ it contains $t^2+t^3$, omits $t^2$, fails to lie in $\mathbb{F}_2[[t^2]]/(t^m)$, and intersects $\mathbb{F}_2[[t^2]]/(t^m)$ in dimension $1/4$; meanwhile, $X \sim \mathrm{Unif}(t\mathbb{F}_q[[t^2]]/(t^m))$ satisfies $H(X+X') = H(X)$ and $H(X \cdot X') \le H(X)$, yet with $d_m := \lceil m/2 \rceil - 1$, $H(X+YZ) - H(X) = H(YZ) \in [(1 - q^{-1}) d_m \log q,\, d_m \log q]$.

### 3. Proposition 1.3 — Frobenius Lift, Generalized Non-Unital Conductor, and Self-Contained Chabauty Rigidity

- For any unital subring $S \subseteq R_m$, characteristic-$p$ Frobenius lifting $x \mapsto x^{p^{e_0 r}}$ ($p^{e_0 r} \ge m$) embeds $E_0 = S \bmod t$ into $S$; given coprime positive valuations $a_1, \dots, a_r \in \Gamma(S)$ with Brauer bound $B_r \le L(L-1)$, residue surjectivity forces $t^{\min(m, B_r)} R_m \subseteq S$.
- **Generalized Non-Unital, Non-Surjective Conductor:** Without assuming $1 \in S$ or residue surjectivity, any (possibly non-unital) subring $S \subseteq R_m$ containing $f$ elements of common valuation $N$ with $\mathbb{F}_p$-basis leading coefficients plus coprime positive valuations satisfies $t^{\min(m, N + B_r)} R_m \subseteq S$, yielding the sharp $\sqrt{\eta m}$ top-scale dichotomy for $\eta \in (0, 1)$ and self-contained Chabauty limit classification (via Lemma 2.3).

### 4. Theorem 1.4 — BSG-Free Zero-Divisor Entropic Approximate-Subring Classification in $R_m$

- *(a) Five-line zero-divisor stabilizer bound & homomorphism contraction:* For every $H \le (R_m, +)$ and every $b \in R_m$ (units and zero-divisors alike),

```math
\Phi_H(b)\log p = H(U_H + b U'_H) - H(U_H) \le \bigl(H(X + b X') - H(X)\bigr) + 2\, d[X; U_H],
```

  and for every homomorphism $\phi$, $d[\phi(A); \phi(B)] \le d[A; B]$, giving $\log|\pi_\ell(H)| \ge H(\pi_\ell(X)) - 2\, d[X; U_H]$.
- *(b) Unconditional half-mass direct affine twisted-tree classification:* With zero BSG, zero dyadic level sets, and zero unit-support hypothesis, under the single explicit slack bound $\varepsilon m + 2 \le (\kappa^2 \delta_0 / 20) m$ (with $r_0 = \lfloor 4/\kappa \rfloor$, $r_1 = \lceil 3/\kappa \rceil$, $C_{\mathrm{PFR}} = 6$ for $p = 2$ or $128 p^3$ for all primes $p \ge 2$), every max-ball $\kappa$-Frostman non-full $c_{\mathrm{ent}}$-entropic approximate subring $X$ on $R_m$ admits a subset $B^* \subseteq \mathrm{supp}(X)$ with $\mathbb{P}(X \in B^*) \ge 1/2$ and an admissible triple $(d, e, \gamma)$ with $d \ge 1$, $df/e \ge 2$, and $e/(df) \ge \kappa/2$ such that $B^* \in \mathcal{T}_{d,e,\gamma}(\lceil \delta_0 m \rceil)$.

### 5. Corollary 1.5 — Unconditional Generator-Escaped & Uniform Cantor Entropic Expansion

- *(a) Generator-escaped ring expansion (zero tree hypothesis):* Adding a bounded-valuation basis-plus-shift generator tuple $F_0 = \{r_1, \dots, r_f, r_*\}$ ($N + 1 < \delta_0 m$) forces unconditional expansion $> c_{\mathrm{ent}} f m \log p$ (both all-primes $C_{\mathrm{PFR}} = 128 p^3$ and characteristic-2 $C_{\mathrm{PFR}} = 6$).
- *(b) Uniform Cantor expansion:* For $X \sim \mathrm{Unif}(\rho_m(C_D))$ ($D \subseteq \mathbb{F}_q$ not in a proper affine $\mathbb{F}_{p^e}$-line, $2 \le (\kappa^2 \delta_0 / 20) m$, $\max(4, |D|+1) \le \delta_0 m$), the bound $\max(H(X+X') - H(X),\, H(X+YZ) - H(X)) > c_{\mathrm{ent}} f m \log p$ holds unconditionally at arbitrarily small dimension $\log_q |D| \in (0, 1)$ (both all-primes $C_{\mathrm{PFR}} = 128 p^3$ and characteristic-2 $C_{\mathrm{PFR}} = 6$).

---

## Honest Verification Boundary

`CharpEVSubrings` (**6,152 lines across 6 Lean 4.36.0 files**, **54 exported theorems** audited via `#print axioms`) enforces strict Lean 4.36.0 kernel hygiene (`autoImplicit = false`, `relaxedAutoImplicit = false`, zero `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `partial`, `opaque`, or `extern`, and `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`).

| Tier | Modules / Scope | Paper Results |
| :--- | :--- | :--- |
| **Tier 1 (Machine-Verified in Lean 4.36.0 — 6,152 lines, 54 audited theorems)** | `ObstructionAtlas.lean` (1,478 lines), `FrobeniusCoinConductor.lean` (662 lines), `EntropicStabilizerCore.lean` (1,024 lines), `EntropicRingClassification.lean` (2,237 lines), `Section2AuxLemmas.lean` (672 lines), `CharpEVSubrings.lean` (79 lines) | Proposition 1.2(a)-(c) finite-ring statements (both unital and non-unital ideal flags) and algebraic cores of (d) (including $t^2 \notin \mathbb{F}_2[[t^2+t^3]]/(t^m)$); Proposition 1.3(a)-(b) (including true non-unital `nonunital_subring_generalized_conductor_no_residue_surj`) and finite-scale (c) (100% end-to-end); Theorem 1.4(a)-(b) and Corollary 1.5(a)-(b) (`corollary1_5a_*`, `corollary1_5b_*`, 100% end-to-end in BOTH all-primes $C_{\mathrm{PFR}} = 128 p^3$ and char-2 $C_{\mathrm{PFR}} = 6$ versions); auxiliary finite-scale/algebraic lemmas supporting Section 2 (`Section2AuxLemmas.lean`: `discrete_marstrand_energy_identity`, `hensel_lth_root_exists_truncPoly`, `minimal_k_subring_surj_reduction`, `purely_inseparable_pow_mem`) |
| **Tier 2 (Paper-Verified Analytic / Galois)** | Continuous analytic, measure-theoretic, Galois, asymptotic, and Chabauty passages in `paper/main.tex` | Theorem 1.1 continuous analytic/Galois proof (Davies Frostman lemma, continuous Marstrand MCT, ultrametric Steinhaus, Galois closure & Weak Approximation in F. K. Schmidt valuation rigidity, self-contained closed-subring Lemma 2.3, universal measurability Remark 2.4, Lusin–Sierpiński/Pettis Remark 2.5, sparse-gap $F_\sigma$ Proposition 2.6); Proposition 1.2 asymptotic $[0,1]$ limit, $\dim = 1/4$ intersection formula, and conditioning lower bound $H(YZ) \ge (1 - q^{-1}) d_m \log q$ (plus C3/C5); Proposition 1.3(c) sharpness count $a(a-1)/2$ & Chabauty compactness limit (plus C4); Remark 4.5 non-uniform high-Frostman Cantor extension & 0.6/0.4 mixture sharpness (plus C7) |

---

## Reproducibility

### 1. Deterministic Dual-Litmus Numerical Controls (`C1`-`C8`)

Uses **Python 3 standard library only** (zero third-party packages, zero random seeds; runtime around 1.5 s):

```bash
python scripts/verify_charp_ev_subrings.py
```

### 2. Automated Repository Audit (Static + Live Lean 4.36.0 + `#print axioms`)

```bash
python scripts/verify_lean_audit.py --static-only
cd lean && lake exe cache get && lake build && cd ..
python scripts/verify_lean_audit.py
```

## License

Released under the [MIT License](LICENSE).

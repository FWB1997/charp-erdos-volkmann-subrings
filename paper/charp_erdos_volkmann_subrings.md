# Positive-Characteristic Erdős–Volkmann Subrings, Multi-Step Flag Obstructions, and BSG-Free Entropic Approximate Subrings over $\mathbb{F}_q((t))$

*Synchronized technical Markdown companion to [`paper/main.tex`](main.tex).*

---

## 1. Overview and Main Theorems

Let $K = \mathbb{F}_q((t))$ ($q = p^f$, arbitrary prime $p \ge 2$, $f \ge 1$) with valuation ring $\mathcal{O}_K = \mathbb{F}_q[[t]]$, normalized valuation $v_t$, ultrametric $|x|_t = q^{-v_t(x)}$, and truncated local rings $R_m = \mathcal{O}_K / (t^m) \cong \mathbb{F}_q[t]/(t^m)$ with projections $\rho_m : \mathcal{O}_K \to R_m$ and $\pi_\ell : R_m \to R_\ell$ ($0 \le \ell \le m$).

### Theorem 1.1 (Analytic Subring Rigidity in $\mathbb{F}_q((t))$)
- **(a) Unconditional Closedness of Finite-Index Subfields:** Every subfield $F \subseteq K$ with $[K : F] < \infty$ is closed in $K$ (with zero measurability hypothesis); in particular, $F \cong \mathbb{F}_{p^e}((\varpi_F))$ is a complete local field with $\mathcal{O}_F = F \cap \mathcal{O}_K$ and $\dim_{\mathrm{H}}(F) = \dim_{\mathrm{H}}(\mathcal{O}_F) = 1/[K : F]$.
- **(b) Complete Classification:** Every analytic subring $R \subseteq K$ (not assumed unital or bounded) satisfies either:
  1. $\dim_{\mathrm{H}}(R) = 0$ (where $\overline{\mathrm{Frac}(R)}$ may still equal $K$, witnessed by $\mathbb{F}_q[t]$ and the explicit uncountable $F_\sigma$ sparse-gap subring $R_{\mathrm{gap}}$ with $N_k = 2^{k^2}, M_k = 2^{k^2+k}$); or
  2. $\dim_{\mathrm{H}}(R) > 0$, in which case $F := \mathrm{Frac}(R)$ is a closed subfield of $K$ of finite index $[K : F] = (f/e) d < \infty$ ($e \mid f$, $d \ge 1$), $R$ is an **open (hence automatically closed)** subring of $F$ ($\varpi_F^N \mathcal{O}_F \subseteq R \subseteq \mathcal{O}_F$ if bounded, and $R = F$ if unbounded), and

```math
\dim_{\mathrm{H}}(R) = \dim_{\mathrm{H}}(F) = \dim_{\mathrm{H}}\bigl(\overline{\mathrm{Frac}(R)}\bigr) = \frac{1}{[K : F]} = \frac{e}{fd} \in \left\{\frac{1}{n} : n \ge 1\right\}.
```

  More generally, the same open-subring conclusion holds for any universally measurable subring $R \subseteq K$ of positive Frostman capacity (Remark 2.4).

### Proposition 1.2 (Finite-Scale Obstruction Atlas over $R_m$)
- **(a) Ascending Ideal-Flag Subrings & Non-Ideal Failure:** For any ascending chain of closed subfields $F_1 \subseteq \dots \subseteq F_r \subseteq K$ and integers $n_j \ge 0$, $\sum_{j=1}^r \varpi_{F_j}^{n_j} \mathcal{O}_{F_j} \pmod{t^m}$ is an exact subring of $R_m$ (unital whenever $n_1 = 0$). In particular, $S_{\mathrm{flag}}(m) = \mathbb{F}_q[[t^2]]/(t^m) + t^{\lfloor m/2 \rfloor} R_m$ has size $q^{\lceil \lfloor m/2 \rfloor/2 \rceil + m - \lfloor m/2 \rfloor}$ (asymptotic dimension $3/4 > 1/2$), is uniformly $(1/2)$-Frostman at every scale $1 \le k \le m$, and is closed under addition and multiplication ($H(X+X') - H(X) = H(X+YZ) - H(X) = 0$). Conversely, non-ideal sums fail closure: $\mathbb{F}_q[[t^4]] + t\mathbb{F}_q[[t^2]] \pmod{t^{10}}$ contains $t$ but omits $t^2$.
- **(b) Square-Zero Submodules & Nilpotent Non-Doubling:** For any $a \ge 1$ ($2a \le m$) and $\mathbb{F}_q$-subspace $W \le t^a R_{2a}$, $\mathbb{F}_q + W + t^{2a} R_m$ is an exact unital subring with arbitrary local density $\alpha \in [0, 1]$ on $[a, 2a)$. For every $m \ge 6$, $S_m = \mathbb{F}_q + t^{\lfloor m/3 \rfloor} R_m$ satisfies $|S_m + t S_m| = q |S_m| \ll |S_m|^2$.
- **(c) Four-Way Stabilizer Collapse vs. Approximate Stabilizer:** For $H_m = \mathbb{F}_q[[t^2]]/(t^m) \oplus \mathbb{F}_p t$ ($m \ge 3$), $|\mathrm{Stab}_\times(H_m)|$ equals $p^3$ ($m = 3, f = 1$), $pq$ ($m = 3, f \ge 2$), $p$ (even $m \ge 4$), and $pq$ (odd $m \ge 5$), whereas $\Phi_{H_m}(x) := \dim_{\mathbb{F}_p}(H_m + x H_m) - \dim_{\mathbb{F}_p}(H_m) \le 1$ for every $x \in \mathbb{F}_q[[t^2]]/(t^m)$.
- **(d) Non-Monomial Subring & Shifted-Subring Entropy:** $\mathbb{F}_2[[t^2+t^3]]/(t^m)$ has cardinality $2^{\lceil m/2 \rceil}$, every nonzero element has even valuation, and for $m \ge 4$ it contains $t^2+t^3$, omits $t^2$, fails to lie in $\mathbb{F}_2[[t^2]]/(t^m)$, and intersects $\mathbb{F}_2[[t^2]]/(t^m)$ in dimension $1/4$. For $X \sim \mathrm{Unif}(t\mathbb{F}_q[[t^2]]/(t^m))$ ($m \ge 3$), $H(X+X') = H(X)$ and $H(X \cdot X') \le H(X)$, whereas with $d_m := \lceil m/2 \rceil - 1$, $H(X + YZ) - H(X) = H(YZ) \in [(1 - q^{-1}) d_m \log q,\, d_m \log q]$.

### Proposition 1.3 (Frobenius Residue Lift, Generalized Brauer–Frobenius Conductor, and Self-Contained Chabauty Rigidity)
- **(a) Frobenius Lift:** For any unital subring $S \subseteq R_m$ with residue subfield $E_0 = S \bmod t$ ($|E_0| = p^{e_0}$) and $p^{e_0 r} \ge m$, $x \mapsto x^{p^{e_0 r}}$ embeds $E_0$ canonically into $S$.
- **(b) Brauer–Frobenius & Generalized Non-Unital, Non-Surjective Conductors:** Given coprime positive valuations $a_1, \dots, a_r \in \Gamma(S)$ with $d_j = \gcd(a_1, \dots, a_j)$ and $B_r = \sum_{j=2}^r a_j (d_{j-1}/d_j - 1) \le L(L-1)$: if $S \bmod t = \mathbb{F}_q$, then $t^{\min(m, B_r)} R_m \subseteq S$; more generally, without any unitality ($1 \in S$) or residue surjectivity assumption, $f$ elements of common valuation $N \ge 0$ with $\mathbb{F}_p$-basis leading coefficients plus coprime positive valuations force $t^{\min(m, N + B_r)} R_m \subseteq S$.
- **(c) Sharp $\sqrt{\eta m}$ Dichotomy & Self-Contained Chabauty Classification:** For $\eta \in (0, 1)$, if $|S| \le q^{(1-\eta)m}$, then $S$ cannot simultaneously satisfy $S \bmod t = \mathbb{F}_q$ and $\gcd(\Gamma(S) \cap [1, \lfloor \sqrt{\eta m} \rfloor]) = 1$ (sharp via $\mathbb{F}_q[[t^a, t^{a+1}]]/(t^m)$ omitting $a(a-1) - 1$). Identifying $S_m \le R_m$ with $\rho_m^{-1}(S_m) \le \mathcal{O}_K$, any Chabauty limit $S_\infty$ with $\limsup (\log_q |S_m|)/m < 1$ is non-open (using $N \ge 1$ and the Generalized Non-Surjective Conductor), so by the self-contained Lemma 2.3 (zero external companion-preprint dependency) either $S_\infty$ is finite or $\mathrm{Frac}(S_\infty) \subsetneq K$ is the unique minimal closed subfield containing $S_\infty$.

### Theorem 1.4 (BSG-Free Entropic Approximate-Subring Classification in $R_m$)
- **(a) Five-Line Zero-Divisor Stabilizer Bound & Homomorphism Contraction:**
  - For every $H \le (R_m, +)$ and every $b \in R_m$ (units and zero-divisors alike),
    $$\Phi_H(b)\log p = H(U_H + b U'_H) - H(U_H) \le \bigl(H(X + b X') - H(X)\bigr) + 2\, d[X; U_H].$$
  - For every homomorphism $\phi$, $d[\phi(A); \phi(B)] \le d[A; B]$, yielding $\log|\pi_\ell(H)| \ge H(\pi_\ell(X)) - 2\, d[X; U_H]$.
- **(b) Unconditional Half-Mass Direct Affine Twisted-Tree Classification:** Under the single explicit slack condition $\varepsilon m + 2 \le (\kappa^2 \delta_0 / 20) m$ (with $r_0 = \lfloor 4/\kappa \rfloor$, $r_1 = \lceil 3/\kappa \rceil$, $u_{\mathrm{fac}} = f(4r_0+2)+r_0+r_1$, $r_{\mathrm{tot}} = 2r_0+2r_1+(f-1)(8r_0+1)$, $\delta_0 = \min(\eta/8, 1/2)/u_{\mathrm{fac}}$, $C_{\mathrm{PFR}} = 6$ for $p = 2$ or $128 p^3$ for all $p \ge 2$, and $c_{\mathrm{ent}} = \min(\frac{\kappa\eta}{64 C_{\mathrm{PFR}}}, \frac{\kappa\eta^2}{256 f r_{\mathrm{tot}}(2 + 2 C_{\mathrm{PFR}})})$), every max-ball $\kappa$-Frostman $X$ on $R_m$ with $H(X) \le (1-\eta) f m \log p$ and $\max(H(X+X')-H(X), H(X+YZ)-H(X)) \le c_{\mathrm{ent}} f m \log p$ admits $B^* \subseteq \mathrm{supp}(X)$ with $\mathbb{P}(X \in B^*) \ge 1/2$ and $(d, e, \gamma)$ with $d \ge 1$, $df/e \ge 2$, and $e/(df) \ge \kappa/2$ such that $B^* \in \mathcal{T}_{d,e,\gamma}(\lceil \delta_0 m \rceil)$ (zero BSG, zero unit assumption).

### Corollary 1.5 (Unconditional Generator-Escaped & Uniform Cantor Expansion)
- **(a) Generator-Escaped Ring Expansion (Zero Tree Hypothesis):** Adding a bounded-valuation basis-plus-shift generator tuple $F_0 = \{r_1, \dots, r_f, r_*\}$ ($N + 1 < \delta_0 m$) forces expansion $> c_{\mathrm{ent}} f m \log p$ (formalized in both all-primes $C_{\mathrm{PFR}} = 128 p^3$ and characteristic-2 $C_{\mathrm{PFR}} = 6$ versions).
- **(b) Uniform Cantor Expansion:** For $X \sim \mathrm{Unif}(\rho_m(C_D))$ ($D \subseteq \mathbb{F}_q$ not in a proper affine $\mathbb{F}_{p^e}$-line, $2 \le (\kappa^2 \delta_0 / 20) m$, $\max(4, |D|+1) \le \delta_0 m$), $\max(H(X+X')-H(X), H(X+YZ)-H(X)) > c_{\mathrm{ent}} f m \log p$ holds unconditionally at arbitrarily small dimension $\log_q |D| \in (0, 1)$ (formalized in both all-primes $C_{\mathrm{PFR}} = 128 p^3$ and characteristic-2 $C_{\mathrm{PFR}} = 6$ versions; sharpness via the $0.6/0.4$ mixture in Remark 4.5 / C7).

---

## 2. Deterministic Dual-Litmus Numerical Controls (`C1`-`C8`)

Verified via `python scripts/verify_charp_ev_subrings.py` (Python 3 standard library only, zero random seeds, runtime 1.49 s):

| Control | Target / Litmus | Live Exact Verification Summary |
| :--- | :--- | :--- |
| **C1** | Stabilizer collapse vs. $\Phi_H$ | $\mathbb{F}_2[t]/(t^3)$: 8; $\mathbb{F}_4[t]/(t^3)$: 8 ($pq$); $\mathbb{F}_2[t]/(t^6)$: 2 ($p$); $\mathbb{F}_2[t]/(t^7)$: 4 ($pq$); $\mathbb{F}_3[t]/(t^5)$: 9 ($pq$); $\mathbb{F}_4[t]/(t^4)$: 2 ($p$); all with $\max \Phi_H \le 1$. |
| **C2** | Nilpotent & square-zero subrings | $\mathbb{F}_2[t]/(t^9)$: $128 \to 256 = 2|S_m|$; $\mathbb{F}_3[t]/(t^6)$: $243 \to 729 = 3|S_m|$; square-zero $\mathbb{F}_2[t]/(t^{10})$: exact subring, local density $2/3$ on $[3, 6)$. |
| **C3** | Ideal flag vs. non-ideal failure | 2-step flag $\mathbb{F}_2[t]/(t^8)$ ($\dim = 0.750$), $\mathbb{F}_2[t]/(t^{10})$ ($\dim = 0.800$), $\mathbb{F}_3[t]/(t^6)$ ($\dim = 0.833$): all $(1/2)$-Frostman, $dH = 0$; 3-step monomial/non-monomial ideal flags (`|S|=32`, subring=True) vs. $\mathbb{F}_2[[t^4]] + t\mathbb{F}_2[[t^2]]$ (subring=False, $t^2$ missing). |
| **C4** | Frobenius lift & Brauer conductors | $(w+t+t^2)^{16} = w$ in $\mathbb{F}_4[t]/(t^8)$; Brauer $B_r$ on 5 tuples including $(6,10,15)$; non-surjective $\langle t^2, wt^2, t^3 \rangle \subset \mathbb{F}_4[t]/(t^{10})$ has $S \bmod t = \mathbb{F}_2$ yet $t^5 R_{10} \subseteq S$; sharpness $\mathbb{F}_2[[t^4, t^5]]/(t^{16})$ (conductor $12$). |
| **C5** | Non-monomial & shifted subring | $\mathbb{F}_2[[t^2+t^3]]/(t^8)$ ($|S|=16$, intersection $\dim = 1/4$); $t\mathbb{F}_2[[t^2]]/(t^8)$: $dH(X+X') = 0$, $dH(X\cdot X') = -1.273$, $H(X+YZ)-H(X) = 2.727 = H(YZ) \in [1.500, 3.000]$. |
| **C6** | 5-line stabilizer & Ruzsa contraction | $\mathbb{F}_3[t]/(t^4)$ (54 units + 27 zero-divisors, min slack $0.0070 \ge 0$, excess $0.00$); $\mathbb{F}_2[t]/(t^6)$ (32 units + 32 zero-divisors, min slack $0.0075 \ge 0$, excess $0.00$). |
| **C7** | Expansion vs. traps & Cantor sharpness | $\mathbb{F}_5[[t^2]]/(t^4)$ ($dH(X+YZ)=0$, $dH(X+tX')=+2.0000$); $C_{\{0,1\}}$ ($\dim=0.431$, $dH(X+YZ)=+1.1014$); $\mathbb{F}_2[[t]]/(t^4) \subset \mathbb{F}_4[t]/(t^4)$ ($t$-trapped, $w$-escaped $+2.0000$); Cantor sharpness $0.25 < 0.50$ vs. $0.6/0.4$ mixture $0.70 > 0.50$. |
| **C8** | Hensel $\ell$-th root & Marstrand identity | Hensel valuations `[1, 2, 4, 8, 16, 32]` for $(p, \ell) \in \{(2,3), (3,2), (5,2)\}$; Marstrand $\mathrm{avg}_v E_3(v) = 2.0000000000$ exact (`|diff| = 0.00e+00`). |

---

## 3. Lean 4.36.0 Verification Architecture

All finite-ring algebraic, combinatorial, and entropic engines are formalized in `lean/CharpEVSubrings/` (**6,152 total Lean lines across 6 files**: `ObstructionAtlas.lean` [1,478 lines], `FrobeniusCoinConductor.lean` [662 lines], `EntropicStabilizerCore.lean` [1,024 lines], `EntropicRingClassification.lean` [2,237 lines], `Section2AuxLemmas.lean` [672 lines], and umbrella `#print axioms` file `CharpEVSubrings.lean` [79 lines]; **54 exported theorems** audited via `#print axioms`, `autoImplicit = false`, `relaxedAutoImplicit = false`, zero `sorry`, zero `native_decide`, zero custom axioms, depending strictly on `mathlib4`, `teorth/pfr`, and `charp_sumproduct_fourier` with axioms exclusively in `{propext, Classical.choice, Quot.sound}`). See Table 2 of [`paper/main.tex`](main.tex) for the exact sub-item Tier 1 vs. Tier 2 boundary.

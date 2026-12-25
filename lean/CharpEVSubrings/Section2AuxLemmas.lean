module

public import CharpSumProduct.TruncPolyRing
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Auxiliary Finite-Scale and Algebraic Lemmas Supporting Section 2

This module formalizes four families of finite-scale and algebraic auxiliary lemmas
supporting the continuous proof of Theorem 1.1 in Section 2 (note: the continuous
measure-theoretic, analytic, and Galois-theoretic proof of Theorem 1.1 itself is Tier 2
paper-verified):
1. Purely inseparable power closure, Frobenius additivity, and the `p^r`-th power subfield
   (`charP_add_pow_prime_pow`, `powPrimePowSubfield`, `purely_inseparable_pow_mem`);
2. Edgar-Miller Lemma 3.3 minimal-`k` algebraic reduction without `1 ∈ R`
   (`minimal_k_subring_surj_reduction`, `minimal_k_subring_surj_reduction_field`);
3. Quadratic Hensel Newton iteration and `ℓ`-th root existence in `1 + t TruncPoly F m`
   (`hensel_lth_root_newton_step`, `hensel_lth_root_exists_truncPoly`);
4. Exact finite-scale ultrametric Marstrand 1-energy identity on `(TruncPoly F m)^n`
   (`card_dot_eq_zero`, `discrete_marstrand_energy_identity`).
-/

@[expose] public section

namespace CharpEVSubrings

open CharpSumProduct

/-! ## 1. Purely Inseparable Power Closure and Frobenius Subfield -/

section PurelyInseparable

/-- In prime characteristic `p`, raising to the `p^r`-th power is additive. -/
theorem charP_add_pow_prime_pow {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a b : K) (r : ℕ) :
    (a + b) ^ (p ^ r) = a ^ (p ^ r) + b ^ (p ^ r) :=
  add_pow_char_pow a b p r

/-- The subfield `K^{p^r}` of `p^r`-th powers in a field `K` of prime characteristic `p`. -/
def powPrimePowSubfield (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) :
    Subfield K where
  carrier := {y : K | ∃ x : K, x ^ (p ^ r) = y}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, mul_pow a b (p ^ r)⟩
  one_mem' := ⟨1, one_pow _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, add_pow_char_pow a b p r⟩
  zero_mem' := ⟨0, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    have h : (a + (-a)) ^ (p ^ r) = a ^ (p ^ r) + (-a) ^ (p ^ r) := add_pow_char_pow a (-a) p r
    rw [add_neg_cancel, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, inv_pow a (p ^ r)⟩

@[simp] lemma mem_powPrimePowSubfield {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (r : ℕ) {y : K} :
    y ∈ powPrimePowSubfield K p r ↔ ∃ x : K, x ^ (p ^ r) = y :=
  Iff.rfl

/-- If `x^(p^s) ∈ E` for a subfield `E ≤ K` and `s ≤ r`, then `x^(p^r) ∈ E`. -/
theorem purely_inseparable_pow_mem {K : Type*} [Field K] (E : Subfield K) (p : ℕ)
    {x : K} {s r : ℕ} (hsr : s ≤ r) (hx : x ^ (p ^ s) ∈ E) :
    x ^ (p ^ r) ∈ E := by
  have hpow : p ^ r = p ^ s * p ^ (r - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsr]
  rw [hpow, pow_mul]
  exact E.pow_mem hx (p ^ (r - s))

end PurelyInseparable

/-! ## 2. Edgar-Miller Lemma 3.3 Minimal-`k` Algebraic Reduction (without `1 ∈ R`) -/

section EdgarMillerReduction

/-- Abstract algebraic core of Edgar-Miller Lemma 3.3 without assuming `1 ∈ R`:
if `R` is an additive subgroup of a commutative ring `K` closed under multiplication,
and `e : Fin (k + 1) → K` lies in `R` with `∑ i, c i * e i = 0`, then for every
`x : Fin (k + 1) → K` in `R`, `e (Fin.last k) * (∑ i, c i * x i)` collapses to a
`k`-term linear combination of elements in `R`. -/
theorem minimal_k_subring_surj_reduction {K : Type*} [CommRing K]
    (R : AddSubgroup K) (hR_mul : ∀ a ∈ R, ∀ b ∈ R, a * b ∈ R)
    {k : ℕ} (c e x : Fin (k + 1) → K)
    (he_mem : ∀ i, e i ∈ R) (hx_mem : ∀ i, x i ∈ R)
    (he_sum : ∑ i : Fin (k + 1), c i * e i = 0) :
    e (Fin.last k) * (∑ i : Fin (k + 1), c i * x i) =
      ∑ j : Fin k, c j.castSucc * (e (Fin.last k) * x j.castSucc - e j.castSucc * x (Fin.last k)) ∧
    ∀ j : Fin k, e (Fin.last k) * x j.castSucc - e j.castSucc * x (Fin.last k) ∈ R := by
  constructor
  · have hlast : c (Fin.last k) * e (Fin.last k) = - ∑ j : Fin k, c j.castSucc * e j.castSucc := by
      rw [Fin.sum_univ_castSucc] at he_sum
      exact eq_neg_of_add_eq_zero_right he_sum
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    have hterm : e (Fin.last k) * (c (Fin.last k) * x (Fin.last k)) =
        - ∑ j : Fin k, c j.castSucc * (e j.castSucc * x (Fin.last k)) := by
      calc
        e (Fin.last k) * (c (Fin.last k) * x (Fin.last k))
            = (c (Fin.last k) * e (Fin.last k)) * x (Fin.last k) := by ring
        _ = (- ∑ j : Fin k, c j.castSucc * e j.castSucc) * x (Fin.last k) := by rw [hlast]
        _ = - ((∑ j : Fin k, c j.castSucc * e j.castSucc) * x (Fin.last k)) := by ring
        _ = - ∑ j : Fin k, c j.castSucc * (e j.castSucc * x (Fin.last k)) := by
            rw [Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    rw [hterm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro j
    exact R.sub_mem (hR_mul _ (he_mem (Fin.last k)) _ (hx_mem j.castSucc))
      (hR_mul _ (he_mem j.castSucc) _ (hx_mem (Fin.last k)))

/-- Field corollary of `minimal_k_subring_surj_reduction` dividing out by `e (Fin.last k) ≠ 0`. -/
theorem minimal_k_subring_surj_reduction_field {K : Type*} [Field K]
    (R : AddSubgroup K) (hR_mul : ∀ a ∈ R, ∀ b ∈ R, a * b ∈ R)
    {k : ℕ} (c e x : Fin (k + 1) → K)
    (he_mem : ∀ i, e i ∈ R) (hx_mem : ∀ i, x i ∈ R)
    (he_ne : e (Fin.last k) ≠ 0)
    (he_sum : ∑ i : Fin (k + 1), c i * e i = 0) :
    ∑ i : Fin (k + 1), c i * x i =
      (e (Fin.last k))⁻¹ *
        ∑ j : Fin k, c j.castSucc * (e (Fin.last k) * x j.castSucc - e j.castSucc * x (Fin.last k)) ∧
    ∀ j : Fin k, e (Fin.last k) * x j.castSucc - e j.castSucc * x (Fin.last k) ∈ R := by
  rcases minimal_k_subring_surj_reduction R hR_mul c e x he_mem hx_mem he_sum with ⟨heq, hmem⟩
  refine ⟨?_, hmem⟩
  rw [← heq, inv_mul_cancel_left₀ he_ne]

end EdgarMillerReduction

/-! ## 3. Quadratic Hensel Newton Iteration and `ℓ`-th Roots in `TruncPoly F m` -/

section HenselTruncPoly

lemma truncPoly_coeff_zero_mul {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a b : TruncPoly F m) :
    (a * b).coeff ⟨0, hm⟩ = a.coeff ⟨0, hm⟩ * b.coeff ⟨0, hm⟩ := by
  rw [TruncPoly.mul_coeff]
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro j _ hj0
      have hjne : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
      simp [hjne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hine : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    simp [hine]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma truncPoly_coeff_zero_pow {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m)
    (a : TruncPoly F m) (n : ℕ) :
    (a ^ n).coeff ⟨0, hm⟩ = (a.coeff ⟨0, hm⟩) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, truncPoly_coeff_zero_mul hm, ih]

lemma truncPoly_coeff_zero_natCast {F : Type*} [CommRing F] {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((n : TruncPoly F m)).coeff ⟨0, hm⟩ = (n : F) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma filtIdeal_mul_mem {F : Type*} [CommRing F] {m r s : ℕ} {a b : TruncPoly F m}
    (ha : a ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m)))
    (hb : b ∈ (filtIdeal (K := F) s : Submodule F (TruncPoly F m))) :
    a * b ∈ (filtIdeal (K := F) (r + s) : Submodule F (TruncPoly F m)) :=
  fun t ht => coeff_mul_eq_zero_of_lower_zero ha hb t ht

lemma filtIdeal_mul_right_mem {F : Type*} [CommRing F] {m r : ℕ} {a : TruncPoly F m}
    (ha : a ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m))) (b : TruncPoly F m) :
    a * b ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m)) := by
  have hb : b ∈ (filtIdeal (K := F) 0 : Submodule F (TruncPoly F m)) :=
    fun _ h => absurd h (Nat.not_lt_zero _)
  simpa only [add_zero] using filtIdeal_mul_mem ha hb

lemma filtIdeal_mul_left_mem {F : Type*} [CommRing F] {m r : ℕ} (a : TruncPoly F m)
    {b : TruncPoly F m}
    (hb : b ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m))) :
    a * b ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m)) := by
  rw [mul_comm]
  exact filtIdeal_mul_right_mem hb a

lemma filtIdeal_pow_mem {F : Type*} [CommRing F] {m r : ℕ} {a : TruncPoly F m}
    (ha : a ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m))) (n : ℕ) :
    a ^ n ∈ (filtIdeal (K := F) (n * r) : Submodule F (TruncPoly F m)) := by
  induction n with
  | zero =>
    intro j hj
    rw [zero_mul] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact filtIdeal_mul_mem ih ha

lemma filtIdeal_anti {F : Type*} [CommRing F] {m r s : ℕ} (hrs : r ≤ s) {a : TruncPoly F m}
    (ha : a ∈ (filtIdeal (K := F) s : Submodule F (TruncPoly F m))) :
    a ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m)) :=
  fun j hj => ha j (lt_of_lt_of_le hj hrs)

lemma eq_zero_of_mem_filtIdeal_of_le {F : Type*} [CommRing F] {m r : ℕ} (hmr : m ≤ r)
    {a : TruncPoly F m}
    (ha : a ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m))) :
    a = 0 := by
  ext j
  exact ha j (lt_of_lt_of_le j.2 hmr)

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (1 - z) * ∑ i ∈ Finset.range n, z ^ i = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Any element of `TruncPoly F m` (over a field `F`) with nonzero constant term is a unit. -/
theorem truncPoly_isUnit_of_coeff_zero_ne_zero {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {u : TruncPoly F m} (hu : u.coeff ⟨0, hm⟩ ≠ 0) :
    IsUnit u := by
  set c : F := u.coeff ⟨0, hm⟩
  set z : TruncPoly F m := 1 - TruncPoly.C c⁻¹ * u
  have hz1 : z ∈ (filtIdeal (K := F) 1 : Submodule F (TruncPoly F m)) := by
    intro j hj
    have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
    rw [hj0]
    simp [z, TruncPoly.C_mul_coeff, c, inv_mul_cancel₀ hu]
  have hzm : z ^ m = 0 := by
    have hmem : z ^ m ∈ (filtIdeal (K := F) (m * 1) : Submodule F (TruncPoly F m)) :=
      filtIdeal_pow_mem hz1 m
    rw [mul_one] at hmem
    exact eq_zero_of_mem_filtIdeal_of_le le_rfl hmem
  refine isUnit_iff_exists_inv.mpr ⟨TruncPoly.C c⁻¹ * ∑ i ∈ Finset.range m, z ^ i, ?_⟩
  have hcu : TruncPoly.C c⁻¹ * u = 1 - z := by simp [z]
  calc
    u * (TruncPoly.C c⁻¹ * ∑ i ∈ Finset.range m, z ^ i)
        = (TruncPoly.C c⁻¹ * u) * ∑ i ∈ Finset.range m, z ^ i := by ring
    _ = (1 - z) * ∑ i ∈ Finset.range m, z ^ i := by rw [hcu]
    _ = 1 - z ^ m := one_sub_mul_geom_sum z m
    _ = 1 := by rw [hzm, sub_zero]

/-- Quadratic Hensel Newton step for `y^ℓ = x` in `TruncPoly F m` when `(ℓ : F) ≠ 0`:
if `y.coeff 0 = 1`, `dInv` is the inverse of `ℓ * y^(ℓ - 1)`, and `y^ℓ - x ∈ filtIdeal k`
(`k ≥ 1`), then `y' = y - (y^ℓ - x) * dInv` preserves constant term `1` and satisfies
`(y')^ℓ - x ∈ filtIdeal (min m (2 * k))`. -/
theorem hensel_lth_root_newton_step {F : Type*} [Field F] {m ℓ k : ℕ}
    (hm : 0 < m) (hℓ : (ℓ : F) ≠ 0) (hk : 1 ≤ k)
    {x y dInv : TruncPoly F m}
    (hy0 : y.coeff ⟨0, hm⟩ = 1)
    (hdInv : ((ℓ : TruncPoly F m) * y ^ (ℓ - 1)) * dInv = 1)
    (hxy : y ^ ℓ - x ∈ (filtIdeal (K := F) k : Submodule F (TruncPoly F m))) :
    let y' : TruncPoly F m := y - (y ^ ℓ - x) * dInv
    y'.coeff ⟨0, hm⟩ = 1 ∧
    y' ^ ℓ - x ∈ (filtIdeal (K := F) (min m (2 * k)) : Submodule F (TruncPoly F m)) := by
  dsimp only
  set e : TruncPoly F m := y ^ ℓ - x
  set δ : TruncPoly F m := -(e * dInv)
  have hδk : δ ∈ (filtIdeal (K := F) k : Submodule F (TruncPoly F m)) :=
    (filtIdeal (K := F) k : Submodule F (TruncPoly F m)).neg_mem (filtIdeal_mul_right_mem hxy dInv)
  have hy'_eq : y - e * dInv = δ + y := by ring
  constructor
  · have hδ0 : δ.coeff ⟨0, hm⟩ = 0 := hδk ⟨0, hm⟩ (lt_of_lt_of_le Nat.zero_lt_one hk)
    rw [hy'_eq, TruncPoly.add_coeff, hδ0, hy0, zero_add]
  · have hℓ_ne : ℓ ≠ 0 := by
      intro h0
      subst h0
      exact hℓ (by simp)
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ_ne
    have hpow : (δ + y) ^ (l' + 1) - x =
        ∑ i ∈ Finset.range l',
          δ ^ (i + 2) * y ^ (l' + 1 - (i + 2)) * ((l' + 1).choose (i + 2) : TruncPoly F m) := by
      rw [add_pow]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.sub_zero, zero_add]
      have h0 : δ ^ 0 * y ^ (l' + 1) * ((l' + 1).choose 0 : TruncPoly F m) = y ^ (l' + 1) := by
        simp
      have h1 : δ ^ 1 * y ^ (l' + 1 - 1) * ((l' + 1).choose 1 : TruncPoly F m) = -e := by
        simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, δ]
        calc
          -(e * dInv) * y ^ l' * ((l' + 1 : ℕ) : TruncPoly F m)
              = -(e * ((((l' + 1 : ℕ) : TruncPoly F m) * y ^ l') * dInv)) := by ring
          _ = -(e * 1) := by
              have hdInv' : (((l' + 1 : ℕ) : TruncPoly F m) * y ^ l') * dInv = 1 := by
                simpa using hdInv
              rw [hdInv']
          _ = -e := by ring
      rw [h0, h1]
      have hcancel : y ^ (l' + 1) - e - x = 0 := by simp [e]
      have hsum_eq :
          (∑ k ∈ Finset.range l',
            δ ^ (k + 1 + 1) * y ^ (l' + 1 - (k + 1 + 1)) *
              ((l' + 1).choose (k + 1 + 1) : TruncPoly F m)) =
          ∑ i ∈ Finset.range l',
            δ ^ (i + 2) * y ^ (l' + 1 - (i + 2)) *
              ((l' + 1).choose (i + 2) : TruncPoly F m) := rfl
      rw [hsum_eq]
      calc
        ((∑ i ∈ Finset.range l',
            δ ^ (i + 2) * y ^ (l' + 1 - (i + 2)) * ((l' + 1).choose (i + 2) : TruncPoly F m)) +
          -e + y ^ (l' + 1)) - x
            = (∑ i ∈ Finset.range l',
                δ ^ (i + 2) * y ^ (l' + 1 - (i + 2)) * ((l' + 1).choose (i + 2) : TruncPoly F m)) +
              (y ^ (l' + 1) - e - x) := by ring
        _ = ∑ i ∈ Finset.range l',
              δ ^ (i + 2) * y ^ (l' + 1 - (i + 2)) * ((l' + 1).choose (i + 2) : TruncPoly F m) := by
              rw [hcancel, add_zero]
    rw [hy'_eq, hpow]
    refine filtIdeal_anti (Nat.min_le_right m (2 * k)) ?_
    refine (filtIdeal (K := F) (2 * k) : Submodule F (TruncPoly F m)).sum_mem fun i _ => ?_
    have hδ2 : δ * δ ∈ (filtIdeal (K := F) (2 * k) : Submodule F (TruncPoly F m)) := by
      have h := filtIdeal_mul_mem hδk hδk
      rwa [← two_mul] at h
    have hterm_eq :
        δ ^ (i + 2) * y ^ (l' + 1 - (i + 2)) * ((l' + 1).choose (i + 2) : TruncPoly F m) =
          (δ * δ) * (δ ^ i * y ^ (l' + 1 - (i + 2)) * ((l' + 1).choose (i + 2) : TruncPoly F m)) := by
      rw [pow_add, pow_two]
      ring
    rw [hterm_eq]
    exact filtIdeal_mul_right_mem hδ2 _

/-- Existence of an `ℓ`-th root in `1 + t TruncPoly F m` for every `m > 0` whenever `(ℓ : F) ≠ 0`. -/
theorem hensel_lth_root_exists_truncPoly {F : Type*} [Field F] {m ℓ : ℕ}
    (hm : 0 < m) (hℓ : (ℓ : F) ≠ 0) {x : TruncPoly F m}
    (hx0 : x.coeff ⟨0, hm⟩ = 1) :
    ∃ y : TruncPoly F m, y.coeff ⟨0, hm⟩ = 1 ∧ y ^ ℓ = x := by
  have hiter : ∀ t : ℕ, ∃ y : TruncPoly F m,
      y.coeff ⟨0, hm⟩ = 1 ∧
      y ^ ℓ - x ∈ (filtIdeal (K := F) (min m (2 ^ t)) : Submodule F (TruncPoly F m)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      intro j hj
      have hj_lt : j.1 < 1 := lt_of_lt_of_le hj (Nat.min_le_right m 1)
      have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.lt_one_iff.mp hj_lt)
      rw [hj0, TruncPoly.sub_coeff, one_pow, TruncPoly.one_coeff, hx0]
      simp
    | succ t ih =>
      rcases ih with ⟨y, hy0, hxy⟩
      by_cases hmt : m ≤ 2 ^ t
      · refine ⟨y, hy0, ?_⟩
        have hmin1 : min m (2 ^ t) = m := Nat.min_eq_left hmt
        have hmin2 : min m (2 ^ (t + 1)) = m :=
          Nat.min_eq_left (le_trans hmt (Nat.pow_le_pow_right (by decide) (Nat.le_succ t)))
        rw [hmin1] at hxy
        rwa [hmin2]
      · have hlt : 2 ^ t < m := Nat.lt_of_not_ge hmt
        rw [Nat.min_eq_right (le_of_lt hlt)] at hxy
        have hd_ne : (((ℓ : TruncPoly F m) * y ^ (ℓ - 1)).coeff ⟨0, hm⟩) ≠ 0 := by
          rw [truncPoly_coeff_zero_mul hm, truncPoly_coeff_zero_natCast hm,
            truncPoly_coeff_zero_pow hm, hy0, one_pow, mul_one]
          exact hℓ
        obtain ⟨dInv, hdInv⟩ :=
          isUnit_iff_exists_inv.mp (truncPoly_isUnit_of_coeff_zero_ne_zero hm hd_ne)
        have hk1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
        have hstep := hensel_lth_root_newton_step hm hℓ hk1 hy0 hdInv hxy
        refine ⟨y - (y ^ ℓ - x) * dInv, hstep.1, ?_⟩
        have hpow_eq : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        rw [hpow_eq]
        exact hstep.2
  rcases hiter m with ⟨y, hy0, hxy⟩
  have hle : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  rw [Nat.min_eq_left hle] at hxy
  exact ⟨y, hy0, sub_eq_zero.mp (eq_zero_of_mem_filtIdeal_of_le le_rfl hxy)⟩

end HenselTruncPoly

/-! ## 4. Exact Finite-Scale Ultrametric Marstrand 1-Energy Identity -/

section DiscreteMarstrand

/-- `t`-adic valuation of `x : TruncPoly F m`, returning `m` when `x = 0`. -/
def truncVal {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (x : TruncPoly F m) : ℕ :=
  if h : (Finset.univ.filter (fun j : Fin m => x.coeff j ≠ 0)).Nonempty then
    ((Finset.univ.filter (fun j : Fin m => x.coeff j ≠ 0)).min' h).1
  else m

lemma truncVal_le {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (x : TruncPoly F m) :
    truncVal x ≤ m := by
  unfold truncVal
  split_ifs with h
  · exact le_of_lt ((Finset.univ.filter (fun j : Fin m => x.coeff j ≠ 0)).min' h).2
  · exact le_rfl

lemma coeff_eq_zero_of_lt_truncVal {F : Type*} [Zero F] [DecidableEq F] {m : ℕ}
    {x : TruncPoly F m} {j : Fin m} (hj : j.1 < truncVal x) :
    x.coeff j = 0 := by
  by_contra hne
  have hmem : j ∈ Finset.univ.filter (fun i : Fin m => x.coeff i ≠ 0) := by simp [hne]
  have hne_set : (Finset.univ.filter (fun i : Fin m => x.coeff i ≠ 0)).Nonempty := ⟨j, hmem⟩
  have hmin : ((Finset.univ.filter (fun i : Fin m => x.coeff i ≠ 0)).min' hne_set) ≤ j :=
    Finset.min'_le _ j hmem
  have hval : truncVal x = ((Finset.univ.filter (fun i : Fin m => x.coeff i ≠ 0)).min' hne_set).1 := by
    unfold truncVal
    simp [hne_set]
  rw [hval] at hj
  exact not_lt_of_ge hmin hj

lemma coeff_truncVal_ne_zero {F : Type*} [Zero F] [DecidableEq F] {m : ℕ}
    {x : TruncPoly F m} (h : truncVal x < m) :
    x.coeff ⟨truncVal x, h⟩ ≠ 0 := by
  by_cases hne : (Finset.univ.filter (fun j : Fin m => x.coeff j ≠ 0)).Nonempty
  · have hmem := Finset.min'_mem (Finset.univ.filter (fun j : Fin m => x.coeff j ≠ 0)) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have heq : (⟨truncVal x, h⟩ : Fin m) =
        (Finset.univ.filter (fun j : Fin m => x.coeff j ≠ 0)).min' hne := by
      ext
      unfold truncVal
      simp [hne]
    rwa [heq]
  · unfold truncVal at h
    simp [hne] at h

/-- Minimum coordinatewise `t`-adic valuation of `w : Fin n → TruncPoly F m`
(returning `m` if `w = 0` or `n = 0`). -/
def minVal {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ} (w : Fin n → TruncPoly F m) : ℕ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.inf' Finset.univ h (fun i => truncVal (w i))
  else m

lemma minVal_le {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ} (w : Fin n → TruncPoly F m) :
    minVal w ≤ m := by
  unfold minVal
  split_ifs with h
  · rcases h with ⟨i, hi⟩
    exact le_trans (Finset.inf'_le (fun i => truncVal (w i)) hi) (truncVal_le (w i))
  · exact le_rfl

lemma minVal_le_truncVal {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    (w : Fin n → TruncPoly F m) (i : Fin n) :
    minVal w ≤ truncVal (w i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold minVal
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun j => truncVal (w j)) (Finset.mem_univ i)

lemma exists_truncVal_eq_minVal {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    (hn : 0 < n) (w : Fin n → TruncPoly F m) :
    ∃ i : Fin n, truncVal (w i) = minVal w := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun j => truncVal (w j))
  refine ⟨i, ?_⟩
  unfold minVal
  simp only [hne, ↓reduceDIte]
  exact hi.symm

/-- Monomial `t^r` in `TruncPoly F m`. -/
def tPow (F : Type*) [Zero F] [One F] (m r : ℕ) : TruncPoly F m :=
  ⟨fun j => if j.1 = r then 1 else 0⟩

/-- Downward coefficient shift `x ↦ x / t^r` (zero-padded above degree `m - 1 - r`). -/
def shiftDown {F : Type*} [Zero F] {m : ℕ} (r : ℕ) (x : TruncPoly F m) : TruncPoly F m :=
  ⟨fun j => if h : r + j.1 < m then x.coeff ⟨r + j.1, h⟩ else 0⟩

lemma tPow_mul_shiftDown {F : Type*} [CommRing F] {m r : ℕ} {x : TruncPoly F m}
    (hx : x ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m))) :
    tPow F m r * shiftDown r x = x := by
  ext k
  rw [TruncPoly.mul_coeff]
  by_cases hkr : k.1 < r
  · rw [hx k hkr]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · dsimp only [tPow]
      have hir : i.1 ≠ r := by omega
      simp [hir]
    · rfl
  · have hrk : r ≤ k.1 := Nat.le_of_not_lt hkr
    have hrm : r < m := lt_of_le_of_lt hrk k.2
    have hkm : k.1 - r < m := lt_of_le_of_lt (Nat.sub_le k.1 r) k.2
    rw [Finset.sum_eq_single (⟨r, hrm⟩ : Fin m)]
    · rw [Finset.sum_eq_single (⟨k.1 - r, hkm⟩ : Fin m)]
      · have hsum : r + (k.1 - r) = k.1 := Nat.add_sub_of_le hrk
        have hlt : r + (k.1 - r) < m := by omega
        change (if r + (k.1 - r) = k.1 then
          (if r = r then (1 : F) else 0) *
            (if h : r + (k.1 - r) < m then x.coeff ⟨r + (k.1 - r), h⟩ else 0)
          else 0) = x.coeff k
        simp only [hlt, ↓reduceDIte]
        simp only [hsum, ↓reduceIte, one_mul]
      · intro j _ hjk
        have hne : r + j.1 ≠ k.1 := fun h => hjk (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hsum
      · have hine : i.1 ≠ r := fun h => hir (Fin.ext h)
        simp [tPow, hine]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `F`-linear dot-product functional `v ↦ ∑ i, v i * w i` on `(TruncPoly F m)^n`. -/
def dotLin {F : Type*} [CommRing F] {m n : ℕ} (w : Fin n → TruncPoly F m) :
    (Fin n → TruncPoly F m) →ₗ[F] TruncPoly F m where
  toFun v := ∑ i : Fin n, v i * w i
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

lemma range_dotLin {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (hn : 0 < n) (w : Fin n → TruncPoly F m) :
    LinearMap.range (dotLin w) = (filtIdeal (K := F) (minVal w) : Submodule F (TruncPoly F m)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine (filtIdeal (K := F) (minVal w) : Submodule F (TruncPoly F m)).sum_mem fun i _ => ?_
    have hwi : w i ∈ (filtIdeal (K := F) (minVal w) : Submodule F (TruncPoly F m)) :=
      fun j hj => coeff_eq_zero_of_lt_truncVal (lt_of_lt_of_le hj (minVal_le_truncVal w i))
    exact filtIdeal_mul_left_mem (v i) hwi
  · intro y hy
    set r := minVal w
    by_cases hrm : r < m
    · obtain ⟨i₀, hi₀⟩ := exists_truncVal_eq_minVal hn w
      have hw_filt : w i₀ ∈ (filtIdeal (K := F) r : Submodule F (TruncPoly F m)) :=
        fun j hj => coeff_eq_zero_of_lt_truncVal (by rw [hi₀]; exact hj)
      have hm0 : 0 < m := Nat.zero_lt_of_lt hrm
      set u : TruncPoly F m := shiftDown r (w i₀)
      have hu0 : u.coeff ⟨0, hm0⟩ ≠ 0 := by
        have hr0 : r + 0 < m := by omega
        have hcoe : u.coeff ⟨0, hm0⟩ = (w i₀).coeff ⟨r, hrm⟩ := by
          simp only [u, shiftDown, add_zero, hrm, ↓reduceDIte]
        rw [hcoe]
        have hlt : truncVal (w i₀) < m := by rw [hi₀]; exact hrm
        have hne := coeff_truncVal_ne_zero hlt
        convert hne using 2
        exact Fin.ext hi₀.symm
      obtain ⟨uInv, huInv⟩ :=
        isUnit_iff_exists_inv.mp (truncPoly_isUnit_of_coeff_zero_ne_zero hm0 hu0)
      set a : TruncPoly F m := shiftDown r y * uInv
      refine ⟨Function.update 0 i₀ a, ?_⟩
      change ∑ i : Fin n, Function.update (0 : Fin n → TruncPoly F m) i₀ a i * w i = y
      rw [Finset.sum_eq_single i₀]
      · simp only [Function.update_self]
        calc
          a * w i₀ = (shiftDown r y * uInv) * (tPow F m r * u) := by
            rw [tPow_mul_shiftDown hw_filt]
          _ = tPow F m r * (shiftDown r y * (u * uInv)) := by ring
          _ = tPow F m r * shiftDown r y := by rw [huInv, mul_one]
          _ = y := tPow_mul_shiftDown hy
      · intro i _ hi
        simp [Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have hle : m ≤ r := Nat.le_of_not_lt hrm
      have hy0 : y = 0 := eq_zero_of_mem_filtIdeal_of_le hle hy
      subst hy0
      exact ⟨0, map_zero _⟩

/-- `F`-linear equivalence `filtIdeal r ≃ₗ[F] (Fin (m - r) → F)` for `r ≤ m`. -/
def filtIdealEquivFun {F : Type*} [CommRing F] {m r : ℕ} (hrm : r ≤ m) :
    (filtIdeal (K := F) r : Submodule F (TruncPoly F m)) ≃ₗ[F] (Fin (m - r) → F) where
  toFun x j := x.1.coeff ⟨r + j.1, by omega⟩
  invFun f :=
    ⟨⟨fun k => if h : r ≤ k.1 then f ⟨k.1 - r, by omega⟩ else 0⟩,
      fun j hj => by simp [Nat.not_le.mpr hj]⟩
  left_inv x := by
    ext k
    by_cases h : r ≤ k.1
    · simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext (Nat.add_sub_of_le h)
    · simp only [h, ↓reduceDIte]
      exact (x.2 k (Nat.lt_of_not_ge h)).symm
  right_inv f := by
    ext j
    have hle : r ≤ r + j.1 := Nat.le_add_right r j.1
    simp only [hle, ↓reduceDIte]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left r j.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_filtIdeal {F : Type*} [Field F] {m r : ℕ} (hrm : r ≤ m) :
    Module.finrank F (filtIdeal (K := F) r : Submodule F (TruncPoly F m)) = m - r := by
  rw [(filtIdealEquivFun hrm).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]

/-- Exact kernel cardinality of the dot product `v ↦ ∑ i, v i * w i` on `(TruncPoly F m)^n`:
there are `q^(n * m - m + minVal w)` solutions `v` to `∑ i, v i * w i = 0`. -/
theorem card_dot_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hn : 0 < n) (w : Fin n → TruncPoly F m) :
    (Finset.univ.filter (fun v : Fin n → TruncPoly F m => ∑ i : Fin n, v i * w i = 0)).card =
      Fintype.card F ^ (n * m - m + minVal w) := by
  classical
  have hker_card :
      (Finset.univ.filter (fun v : Fin n → TruncPoly F m => ∑ i : Fin n, v i * w i = 0)).card =
        Fintype.card (LinearMap.ker (dotLin w)) := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [dotLin]
  rw [hker_card]
  have hfin_dom : Module.finrank F (Fin n → TruncPoly F m) = n * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TruncPoly.finrank_truncPoly, Module.finrank_self, mul_one, smul_eq_mul]
  have hfin_range : Module.finrank F (LinearMap.range (dotLin w)) = m - minVal w := by
    rw [range_dotLin hn w, finrank_filtIdeal (minVal_le w)]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin w)
  rw [hfin_dom, hfin_range] at hrn
  have hmin_le : minVal w ≤ m := minVal_le w
  have hm_le : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  have hfin_ker : Module.finrank F (LinearMap.ker (dotLin w)) = n * m - m + minVal w := by
    omega
  rw [← hfin_ker]
  have heq : LinearMap.ker (dotLin w) ≃ (Fin (Module.finrank F (LinearMap.ker (dotLin w))) → F) :=
    (Module.finBasis F (LinearMap.ker (dotLin w))).equivFun.toEquiv
  rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin]

/-- Exact finite-scale ultrametric Marstrand 1-energy identity on `(TruncPoly F m)^n`:
the averaged projected collision energy over all linear projections `v : Fin n → TruncPoly F m`
equals the exact `t`-adic 1-energy `(∑ x ∈ A, ∑ y ∈ A, q^(minVal (x - y))) / |A|^2`. -/
theorem discrete_marstrand_energy_identity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hn : 0 < n) (A : Finset (Fin n → TruncPoly F m)) :
    (∑ v : Fin n → TruncPoly F m,
      (Fintype.card F : ℝ) ^ m *
        ((((A ×ˢ A).filter (fun xy => ∑ i : Fin n, v i * (xy.1 i - xy.2 i) = 0)).card : ℝ) /
          (A.card : ℝ) ^ 2)) / (Fintype.card F : ℝ) ^ (n * m) =
    (∑ x ∈ A, ∑ y ∈ A, (Fintype.card F : ℝ) ^ (minVal (x - y))) / (A.card : ℝ) ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hswap_nat :
      (∑ v : Fin n → TruncPoly F m,
        ((A ×ˢ A).filter (fun xy => ∑ i : Fin n, v i * (xy.1 i - xy.2 i) = 0)).card) =
      ∑ x ∈ A, ∑ y ∈ A, Fintype.card F ^ (n * m - m + minVal (x - y)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hcard := card_dot_eq_zero hn (x - y)
    rw [Finset.card_filter] at hcard
    simpa only [Pi.sub_apply] using hcard
  have hswap :
      (∑ v : Fin n → TruncPoly F m,
        (((A ×ˢ A).filter (fun xy => ∑ i : Fin n, v i * (xy.1 i - xy.2 i) = 0)).card : ℝ)) =
      ∑ x ∈ A, ∑ y ∈ A, q ^ (n * m - m + minVal (x - y)) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hswap_nat
    simpa [q] using hcast
  have hlhs_factor :
      (∑ v : Fin n → TruncPoly F m,
        q ^ m *
          ((((A ×ˢ A).filter (fun xy => ∑ i : Fin n, v i * (xy.1 i - xy.2 i) = 0)).card : ℝ) /
            (A.card : ℝ) ^ 2)) =
      (q ^ m *
        ∑ v : Fin n → TruncPoly F m,
          (((A ×ˢ A).filter (fun xy => ∑ i : Fin n, v i * (xy.1 i - xy.2 i) = 0)).card : ℝ)) /
        (A.card : ℝ) ^ 2 := by
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hlhs_factor, hswap]
  have hm_le : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  have hmul_sum :
      q ^ m * ∑ x ∈ A, ∑ y ∈ A, q ^ (n * m - m + minVal (x - y)) =
      q ^ (n * m) * ∑ x ∈ A, ∑ y ∈ A, q ^ (minVal (x - y)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hmul_sum, div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero (n * m) hq_ne)]

end DiscreteMarstrand

end CharpEVSubrings

module

public import CharpEVSubrings.EntropicStabilizerCore
public import CharpSumProduct.SubHalfConcrete
public import CharpSumProduct.SubHalfTreeBridge

/-!
# Entropic Approximate-Subring Classification & Applications (Theorem 1.4(b)-(c))

Unconditional end-to-end Lean 4 formalization of:
1. `direct_affine_pureProd_dim_bound_of_sub`: unit-free submodularity bound on `pureProdSetBounded`
   for any `Bstar : Finset (TruncPoly F m)`.
2. `entropic_ring_step23_core`: unconditional Kneser + Mann + Ratio-Subfield Descent + Graded-Slice
   Contradiction engine producing an admissible twisted valuation tree `isTwistedValuationTree d E γ L₀ Bstar`
   with `(finrank E) / (d * finrank F) ≥ κ / 2`.
3. `theorem1_4b_entropic_approx_subring_classification` (all primes `p ≥ 2`, `C_p = 64 p^3`, `σ_p = 2`)
   and `theorem1_4b_entropic_approx_subring_classification_char2` (`p = 2`, `C_2 = 6`, `σ_2 = 1`).
4. `corollary1_5a_generator_escaped_ring_expansion` (and `_char2`): unconditional generator-escaped ring
   expansion with ZERO twisted-tree hypothesis.
5. `cantorFinset`, `cantor_uniform_twisted_tree_mass_lt_half`, and
   `corollary1_5b_uniform_cantor_entropic_expansion` (and `_char2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real CharpSumProduct
open scoped BigOperators Pointwise

namespace CharpEVSubrings

universe uΩ uF

/-! ### Section 1: Unit-Free Pure-Product Submodularity & Direct Twisted-Tree Helpers -/

section DirectPureProdAndTreeHelpers

/-- **Unit-Free Pure-Product Submodularity Bound**:
for ANY `Bstar : Finset (TruncPoly F m)` (with NO unit restriction!) and `K`-submodule
`H ≤ TruncPoly F m`, if `dim(H ⊔ b H) - dim H ≤ k₀` for every `b ∈ Bstar`, then every
`k`-fold pure product `P ∈ pureProdSetBounded Bstar M_star k u` satisfies
`dim(H ⊔ P H) - dim H ≤ k * (2 * k₀)`. -/
theorem direct_affine_pureProd_dim_bound_of_sub
    {K F : Type*} {m : ℕ} [Field K] [Field F] [Algebra K F] [Module.Finite K F] [DecidableEq F]
    (H : Submodule K (TruncPoly F m))
    (Bstar : Finset (TruncPoly F m)) (k₀ M_star k u : ℕ)
    (hB : ∀ b ∈ Bstar,
      Module.finrank K (H ⊔ mulSub b H : Submodule K (TruncPoly F m)) -
        Module.finrank K H ≤ k₀)
    {P : TruncPoly F m}
    (hP : P ∈ pureProdSetBounded Bstar M_star k u) :
    Module.finrank K (H ⊔ mulSub P H : Submodule K (TruncPoly F m)) -
      Module.finrank K H ≤ k * (2 * k₀) := by
  rcases hP with ⟨ds, _, hds_gen, _, _, _, _, rfl⟩
  have hprod : ∏ i : Fin k, ds i = (List.ofFn ds).prod := (List.prod_ofFn (f := ds)).symm
  rw [hprod]
  have hbound := submodularity_mul_prod_uniform_bound H (List.ofFn ds) (2 * k₀) (by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    have hmem := hds_gen i
    unfold genSet at hmem
    rcases Finset.mem_insert.mp hmem with h1 | hsub
    · rw [h1, mulSub_one, sup_idem, Nat.sub_self]
      exact Nat.zero_le _
    · rcases Finset.mem_image.mp hsub with ⟨⟨b₁, b₂⟩, hb_prod, hb_eq⟩
      rcases Finset.mem_product.mp hb_prod with ⟨hb₁, hb₂⟩
      dsimp only at hb_eq
      rw [← hb_eq]
      have hdiff := submodularity_mul_diff_finrank H b₁ b₂
      have h1 := hB b₁ hb₁
      have h2 := hB b₂ hb₂
      omega)
  simpa only [List.length_ofFn] using hbound

/-- Direct twisted-tree equivalence at `M_* + 1` vs `L₀` when `M_*` bounds all active valuations
of `S` below `L₀`. -/
lemma isTwistedValuationTree_iff_of_max_activeVal
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {d : ℕ} {E : Subfield F} {γ : Fˣ} {M_star L₀ : ℕ} (hML : M_star < L₀)
    {S : Finset (TruncPoly F m)}
    (hmax : ∀ a ∈ activeValuations S (L₀ - 1), a ≤ M_star) :
    isTwistedValuationTree d E γ (M_star + 1) S ↔ isTwistedValuationTree d E γ L₀ S := by
  constructor
  · intro hM x hx y hy v hv hzero hne
    have hv_le : v.1 ≤ L₀ - 1 := by omega
    have hv_mem : v.1 ∈ activeValuations S (L₀ - 1) :=
      mem_activeValuations_of_sub hx hy hv_le hzero hne
    have hv_M : v.1 < M_star + 1 := Nat.lt_succ_of_le (hmax v.1 hv_mem)
    exact hM x hx y hy v hv_M hzero hne
  · exact isTwistedValuationTree_mono_L (Nat.succ_le_of_lt hML)

private lemma natCast_finset_gcd_mem_addSubgroup' {M : ℕ} (G : AddSubgroup (ZMod M))
    (S : Finset ℕ) (hS : ∀ a ∈ S, (a : ZMod M) ∈ G) :
    ((S.gcd id : ℕ) : ZMod M) ∈ G := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [G.zero_mem]
  | @insert a s _ ih =>
    rw [Finset.gcd_insert]
    have ha : (a : ZMod M) ∈ G := hS a (Finset.mem_insert_self a s)
    have hs : ((s.gcd id : ℕ) : ZMod M) ∈ G :=
      ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hbez :
        ((Nat.gcd a (s.gcd id) : ℕ) : ZMod M) =
          Nat.gcdA a (s.gcd id) • (a : ZMod M) +
            Nat.gcdB a (s.gcd id) • ((s.gcd id : ℕ) : ZMod M) := by
      have hz := congrArg (Int.cast : ℤ → ZMod M) (Nat.gcd_eq_gcd_ab a (s.gcd id))
      simpa [zsmul_eq_mul, mul_comm] using hz
    change ((Nat.gcd a (s.gcd id) : ℕ) : ZMod M) ∈ G
    rw [hbez]
    exact G.add_mem (G.zsmul_mem ha _) (G.zsmul_mem hs _)

/-- Unit-free analogue of `quotientTree_avoidance_imp_addSubgroup_closure_top`:
if `S : Finset (TruncPoly F m)` avoids every admissible twisted valuation tree
`isTwistedValuationTree d E γ L₀ S`, and `1 ≤ M_* < L₀` bounds `activeValuations S (L₀ - 1)`,
then `activeValuations S M_*` generates `ZMod M_*` and `S` avoids `isTwistedValuationTree 1 E γ (M_* + 1)`
for all proper subfields `E ≠ ⊤`. -/
lemma directTree_avoidance_imp_addSubgroup_closure_top
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (S : Finset (TruncPoly F m)) (L₀ M_star : ℕ)
    (hM_pos : 1 ≤ M_star) (hML : M_star < L₀)
    (hmax : ∀ a ∈ activeValuations S (L₀ - 1), a ≤ M_star)
    (hAvoid : ∀ (d : ℕ) (E : Subfield F) (γ : Fˣ),
      isAdmissibleTreeParam d E → ¬ isTwistedValuationTree d E γ L₀ S) :
    let A₀ := activeValuations S M_star
    AddSubgroup.closure
      ((A₀.image (fun a : ℕ => (a : ZMod M_star)) : Finset (ZMod M_star)) :
        Set (ZMod M_star)) = ⊤ ∧
    (∀ (E : Subfield F), E ≠ ⊤ → ∀ γ : Fˣ,
      ¬ isTwistedValuationTree 1 E γ (M_star + 1) S) := by
  intro A₀
  have : NeZero M_star := ⟨by omega⟩
  constructor
  · set G : AddSubgroup (ZMod M_star) :=
      AddSubgroup.closure
        ((A₀.image (fun a : ℕ => (a : ZMod M_star)) : Finset (ZMod M_star)) :
          Set (ZMod M_star))
    set d : ℕ := Nat.gcd M_star (A₀.gcd id)
    have hd_dvd_M : d ∣ M_star := Nat.gcd_dvd_left _ _
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_M (by omega)
    have hd_eq_one : d = 1 := by
      by_contra hne
      have hd2 : 2 ≤ d := by omega
      apply hAvoid d ⊤ 1 (Or.inl hd2)
      intro x hx y hy v hv hzero hne_v
      have hv_le : v.1 ≤ L₀ - 1 := by omega
      have hv_L : v.1 ∈ activeValuations S (L₀ - 1) :=
        mem_activeValuations_of_sub hx hy hv_le hzero hne_v
      have hv_M : v.1 ≤ M_star := hmax v.1 hv_L
      have hv_A : v.1 ∈ A₀ := mem_activeValuations_of_sub hx hy hv_M hzero hne_v
      have hd_v : d ∣ v.1 := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hv_A)
      exact ⟨hd_v, Subfield.mem_top _⟩
    have hA_mem : ∀ a ∈ A₀, (a : ZMod M_star) ∈ G := fun a ha =>
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    have hgcd_A : ((A₀.gcd id : ℕ) : ZMod M_star) ∈ G :=
      natCast_finset_gcd_mem_addSubgroup' G A₀ hA_mem
    have hM_mem : (M_star : ZMod M_star) ∈ G := by
      rw [ZMod.natCast_self]
      exact G.zero_mem
    have hd_mem : ((d : ℕ) : ZMod M_star) ∈ G := by
      have hbez :
          ((d : ℕ) : ZMod M_star) =
            Nat.gcdA M_star (A₀.gcd id) • (M_star : ZMod M_star) +
              Nat.gcdB M_star (A₀.gcd id) • ((A₀.gcd id : ℕ) : ZMod M_star) := by
        have hz := congrArg (Int.cast : ℤ → ZMod M_star) (Nat.gcd_eq_gcd_ab M_star (A₀.gcd id))
        simpa [d, zsmul_eq_mul, mul_comm] using hz
      rw [hbez]
      exact G.add_mem (G.zsmul_mem hM_mem _) (G.zsmul_mem hgcd_A _)
    have h1_mem : (1 : ZMod M_star) ∈ G := by
      simpa [hd_eq_one] using hd_mem
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = x.val • (1 : ZMod M_star) := by
      simp [nsmul_eq_mul]
    rw [hx_eq]
    exact G.nsmul_mem h1_mem x.val
  · intro E hE γ htree
    exact hAvoid 1 E γ (Or.inr ⟨rfl, hE⟩)
      ((isTwistedValuationTree_iff_of_max_activeVal hML hmax).mp htree)

/-- Direct projection cardinality bound for any twisted valuation tree `S : Finset (TruncPoly F m)`:
if `isTwistedValuationTree d E γ L S` with `1 ≤ d` and `L ≤ m`, then
`|π_L(S)| ≤ |E| ^ ((L + d - 1) / d)`. -/
lemma twistedTree_proj_card_bound_nat
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {d : ℕ} (hd : 1 ≤ d) (E : Subfield F) (γ : Fˣ) {L : ℕ} (hL : L ≤ m)
    (S : Finset (TruncPoly F m)) (hT : isTwistedValuationTree d E γ L S) :
    (S.image (truncMap hL)).card ≤ (Nat.card E) ^ ((L + d - 1) / d) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have htree := tree_branching_card_bound_truncMap (K := E) S L hL
  have hsum_le :
      (∑ j : Fin L, Module.finrank E (leadDiffSpan (K := E) S ⟨j.1, lt_of_lt_of_le j.2 hL⟩)) ≤
        (L + d - 1) / d := by
    have hterm :
        ∀ j : Fin L,
          Module.finrank E (leadDiffSpan (K := E) S ⟨j.1, lt_of_lt_of_le j.2 hL⟩) ≤
            if d ∣ j.1 then 1 else 0 := by
      intro j
      let s : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hL⟩
      split_ifs with hdj
      · have hle_span :
            leadDiffSpan (K := E) S s ≤ Submodule.span E {((γ : F) ^ (j.1 / d))} := by
          rw [leadDiffSpan, Submodule.span_le]
          intro c hc
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨⟨x, y⟩, hxy, rfl⟩
          rcases Finset.mem_filter.mp hxy with ⟨hxyP, hagree⟩
          rcases Finset.mem_product.mp hxyP with ⟨hx, hy⟩
          by_cases hc0 : x.coeff s - y.coeff s = 0
          · rw [hc0]
            exact Submodule.zero_mem _
          · have hzero : ∀ i : Fin m, i.1 < s.1 → (x - y).coeff i = 0 := fun i hi => by
              rw [TruncPoly.sub_coeff, hagree i hi, sub_self]
            have hmemE : ((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s ∈ E :=
              (hT x hx y hy s j.2 hzero hc0).2
            rw [SetLike.mem_coe, Submodule.mem_span_singleton]
            refine ⟨⟨((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s, hmemE⟩, ?_⟩
            change (((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s) * (γ : F) ^ (j.1 / d) =
              x.coeff s - y.coeff s
            calc
              (((γ⁻¹ : Fˣ) : F) ^ (j.1 / d) * (x - y).coeff s) * (γ : F) ^ (j.1 / d)
                  = (((γ⁻¹ : Fˣ) : F) * (γ : F)) ^ (j.1 / d) * (x - y).coeff s := by
                    rw [mul_pow]; ring
              _ = 1 ^ (j.1 / d) * (x - y).coeff s := by
                    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              _ = x.coeff s - y.coeff s := by simp
        calc
          Module.finrank E (leadDiffSpan (K := E) S s)
              ≤ Module.finrank E (Submodule.span E {((γ : F) ^ (j.1 / d))}) :=
                Submodule.finrank_mono hle_span
          _ ≤ 1 := by
                simpa using finrank_span_le_card (R := E) ({((γ : F) ^ (j.1 / d))} : Set F)
      · have hbot : leadDiffSpan (K := E) S s = ⊥ := by
          rw [leadDiffSpan, Submodule.span_eq_bot]
          intro c hc
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨⟨x, y⟩, hxy, rfl⟩
          rcases Finset.mem_filter.mp hxy with ⟨hxyP, hagree⟩
          rcases Finset.mem_product.mp hxyP with ⟨hx, hy⟩
          by_contra hc0
          have hzero : ∀ i : Fin m, i.1 < s.1 → (x - y).coeff i = 0 := fun i hi => by
            rw [TruncPoly.sub_coeff, hagree i hi, sub_self]
          exact hdj (hT x hx y hy s j.2 hzero hc0).1
        rw [hbot, finrank_bot]
    calc
      (∑ j : Fin L, Module.finrank E (leadDiffSpan (K := E) S ⟨j.1, lt_of_lt_of_le j.2 hL⟩))
          ≤ ∑ j : Fin L, (if d ∣ j.1 then 1 else 0) :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = (Finset.univ.filter (fun j : Fin L => d ∣ j.1)).card := by
            rw [Finset.card_filter]
      _ = (L + d - 1) / d := card_filter_dvd_fin hd L
  exact le_trans htree (Nat.pow_le_pow_right Fintype.card_pos hsum_le)

/-- From a twisted valuation tree `isTwistedValuationTree d E γ L S` (`1 ≤ d`, `1 ≤ L ≤ m`)
together with a projected cardinality lower bound `(1/2) * |F|^{κ L - ε m} ≤ |π_L(S)|`
and `ε * m + 2 ≤ (κ / 2) * L`, deduce the exact effective-dimension lower bound
`κ / 2 ≤ [E : ZMod p] / (d * [F : ZMod p])`. -/
lemma twistedTree_effective_dim_ge_half_kappa
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {m : ℕ}
    {d : ℕ} (hd : 1 ≤ d) (E : Subfield F) (γ : Fˣ) {L : ℕ} (hL1 : 1 ≤ L) (hL : L ≤ m)
    (S : Finset (TruncPoly F m)) (hT : isTwistedValuationTree d E γ L S)
    {κ ε : ℝ}
    (hcard : (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (L : ℝ) - ε * (m : ℝ)) ≤
      ((S.image (truncMap hL)).card : ℝ))
    (hslack : ε * (m : ℝ) + 2 ≤ (κ / 2) * (L : ℝ)) :
    κ / 2 ≤ (Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
      ((d : ℝ) * (Module.finrank (ZMod p) F : ℝ)) := by
  set e : ℕ := Module.finrank (ZMod p) (subfieldSubalgebra p E)
  set f : ℕ := Module.finrank (ZMod p) F
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  have hq_ge2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_le_f : e ≤ f := by
    have htower := finrank_subfield_mul_finrank_eq p E
    have hpos : 1 ≤ Module.finrank E F := Module.finrank_pos
    calc
      e = e * 1 := (mul_one e).symm
      _ ≤ e * Module.finrank E F := Nat.mul_le_mul_left e hpos
      _ = f := htower
  have hnat := twistedTree_proj_card_bound_nat hd E γ hL S hT
  rw [card_subfield_eq_pow_finrank p E, ← pow_mul] at hnat
  have hupper_p : ((S.image (truncMap hL)).card : ℝ) ≤ (p : ℝ) ^ (e * ((L + d - 1) / d)) := by
    exact_mod_cast hnat
  have hdiv_le : (((L + d - 1) / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) + 1 := by
    have hnat_le : (L + d - 1) / d * d ≤ L + d - 1 := Nat.div_mul_le_self _ _
    have hreal : (((L + d - 1) / d : ℕ) : ℝ) * (d : ℝ) ≤ (L : ℝ) + (d : ℝ) := by
      have h1 : (((L + d - 1) / d * d : ℕ) : ℝ) ≤ ((L + d : ℕ) : ℝ) := by
        exact_mod_cast le_trans hnat_le (Nat.sub_le (L + d) 1)
      push_cast at h1
      exact h1
    have hdiv := (le_div_iff₀ hd_pos).mpr hreal
    have hsplit : ((L : ℝ) + (d : ℝ)) / (d : ℝ) = (L : ℝ) / (d : ℝ) + 1 := by
      rw [add_div, div_self hd_pos.ne']
    linarith
  have hupper_q : ((S.image (truncMap hL)).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) := by
    have hexp_le : ((e * ((L + d - 1) / d) : ℕ) : ℝ) ≤
        (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) * (f : ℝ) := by
      push_cast
      have hmul : (e : ℝ) * (((L + d - 1) / d : ℕ) : ℝ) ≤ (e : ℝ) * ((L : ℝ) / (d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg e)
      have he_f_real : (e : ℝ) ≤ (f : ℝ) := by exact_mod_cast he_le_f
      have hsimp : (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) * (f : ℝ) =
          (e : ℝ) * ((L : ℝ) / (d : ℝ)) + (f : ℝ) := by
        field_simp
      linarith
    calc
      ((S.image (truncMap hL)).card : ℝ)
          ≤ (p : ℝ) ^ ((e * ((L + d - 1) / d) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; exact hupper_p
      _ ≤ (p : ℝ) ^ ((((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) * (f : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hp_gt1.le hexp_le
      _ = ((p : ℝ) ^ (f : ℝ)) ^ (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) := by
            rw [mul_comm, Real.rpow_mul hp_pos.le]
      _ = (Fintype.card F : ℝ) ^ (((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1) := by
            rw [card_field_eq_pow_finrank p, Nat.cast_pow, Real.rpow_natCast]
  have hlower_q : (Fintype.card F : ℝ) ^ (κ * (L : ℝ) - ε * (m : ℝ) - 1) ≤
      ((S.image (truncMap hL)).card : ℝ) := by
    have hq_inv : (Fintype.card F : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hq_ge2
    calc
      (Fintype.card F : ℝ) ^ (κ * (L : ℝ) - ε * (m : ℝ) - 1)
          = (Fintype.card F : ℝ) ^ (-1 : ℝ) *
              (Fintype.card F : ℝ) ^ (κ * (L : ℝ) - ε * (m : ℝ)) := by
            rw [← Real.rpow_add hq_pos]
            congr 1; ring
      _ ≤ (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (L : ℝ) - ε * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hq_inv (Real.rpow_nonneg hq_pos.le _)
      _ ≤ ((S.image (truncMap hL)).card : ℝ) := hcard
  have hexp_cmp : κ * (L : ℝ) - ε * (m : ℝ) - 1 ≤
      ((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) + 1 :=
    (Real.rpow_le_rpow_left_iff hq_gt1).mp (le_trans hlower_q hupper_q)
  have hL_mul : (κ / 2) * (L : ℝ) ≤ ((e : ℝ) / ((d : ℝ) * (f : ℝ))) * (L : ℝ) := by
    linarith only [hexp_cmp, hslack]
  exact le_of_mul_le_mul_right hL_mul hL_pos

end DirectPureProdAndTreeHelpers

/-! ### Section 2: Unconditional Step 2–3 Core (`entropic_ring_step23_core`) -/

section EntropicRingStep23Core

/-- Explicit upper bound `⌊4 / κ⌋₊` on the Kneser covering parameter `r₀`. -/
noncomputable def r0Bound (κ : ℝ) : ℕ := Nat.floor (4 / κ)

/-- Explicit Mann coarse-block covering parameter `⌈3 / κ⌉₊`. -/
noncomputable def r1Bound (κ : ℝ) : ℕ := Nat.ceil (3 / κ)

/-- Explicit upper bound factor for `u_min / M_*`, `u_field / M_*`, and `(4 r₀ + 2)`. -/
noncomputable def uMinFactor (f : ℕ) (κ : ℝ) : ℕ :=
  f * (4 * r0Bound κ + 2) + r0Bound κ + r1Bound κ

/-- Explicit upper bound on `r_tot = (2 r₀ + 2 r₁) + (f - 1) * (8 r₀ + 1)`. -/
noncomputable def rTotBound (f : ℕ) (κ : ℝ) : ℕ :=
  2 * r0Bound κ + 2 * r1Bound κ + (f - 1) * (8 * r0Bound κ + 1)

/-- Active-valuation density, `M_*` bounds, and `r₀ ≤ r0Bound κ` from the half-mass projected
cardinality lower bound on any `Bstar : Finset (TruncPoly F m)`. -/
lemma activeVal_density_of_half_proj_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 0 < m)
    (Bstar : Finset (TruncPoly F m)) {κ ε δ₀ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ₀ : 0 < δ₀)
    (hL₀_le : Nat.ceil (δ₀ * (m : ℝ)) ≤ m)
    (hε_slack : ε * (m : ℝ) + 2 ≤ (κ ^ 2 * δ₀ / 20) * (m : ℝ))
    (hB_card : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) ≤
        ((Bstar.image (truncMap hk)).card : ℝ)) :
    let L₀ := Nat.ceil (δ₀ * (m : ℝ))
    let T₀ := activeValuations Bstar (m - 1)
    let ε_B := ε + 1 / (m : ℝ)
    let M_star := (activeValuations Bstar (L₀ - 1)).max' ⟨0, zero_mem_activeValuations Bstar (L₀ - 1)⟩
    let A₀ := activeValuations Bstar M_star
    1 ≤ L₀ ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m → κ * (k : ℝ) - ε_B * (m : ℝ) ≤ ((T₀.filter (· < k)).card : ℝ)) ∧
    1 ≤ M_star ∧ M_star < L₀ ∧ M_star ≤ m - 1 ∧ M_star ∈ A₀ ∧
    A₀ = activeValuations Bstar (L₀ - 1) ∧
    (κ / 2) * δ₀ * (m : ℝ) ≤ (M_star : ℝ) ∧
    (M_star : ℝ) < δ₀ * (m : ℝ) ∧
    ε_B * (m : ℝ) / (M_star : ℝ) ≤ κ / 10 ∧
    2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ r0Bound κ := by
  intro L₀ T₀ ε_B M_star A₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_ge2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hεB_m : ε_B * (m : ℝ) = ε * (m : ℝ) + 1 := by
    dsimp only [ε_B]
    rw [add_mul, one_div_mul_cancel hm_pos.ne']
  have hL₀_ge_real : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hL₀_pos : 1 ≤ L₀ := by
    have hpos : (0 : ℝ) < δ₀ * (m : ℝ) := mul_pos hδ₀ hm_pos
    have hceil_pos : (0 : ℝ) < (L₀ : ℝ) := lt_of_lt_of_le hpos hL₀_ge_real
    have : 0 < L₀ := Nat.cast_pos.mp hceil_pos
    omega
  have hε_halfL : ε * (m : ℝ) + 2 ≤ (κ / 2) * (L₀ : ℝ) := by
    have h1 : κ ^ 2 / 20 ≤ κ / 2 := by nlinarith only [hκ, hκ1]
    have h2 : (κ ^ 2 * δ₀ / 20) * (m : ℝ) ≤ (κ / 2) * (δ₀ * (m : ℝ)) := by
      have : 0 ≤ δ₀ * (m : ℝ) := mul_nonneg hδ₀.le hm_pos.le
      nlinarith only [h1, this]
    have h3 : (κ / 2) * (δ₀ * (m : ℝ)) ≤ (κ / 2) * (L₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hL₀_ge_real (by linarith only [hκ])
    linarith only [hε_slack, h2, h3]
  have hdens : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      κ * (k : ℝ) - ε_B * (m : ℝ) ≤ ((T₀.filter (· < k)).card : ℝ) := by
    intro k hk1 hkm
    have hcard := hB_card k hkm hk1
    have hq_inv : (Fintype.card F : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hq_ge2
    have hlower : (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε_B * (m : ℝ)) ≤
        ((Bstar.image (truncMap hkm)).card : ℝ) := by
      calc
        (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε_B * (m : ℝ))
            = (Fintype.card F : ℝ) ^ (-1 : ℝ) *
                (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) := by
              rw [← Real.rpow_add hq_pos, hεB_m]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hq_inv (Real.rpow_nonneg hq_pos.le _)
        _ ≤ ((Bstar.image (truncMap hkm)).card : ℝ) := hcard
    have htree : ((Bstar.image (truncMap hkm)).card : ℝ) ≤
        (Fintype.card F : ℝ) ^ (((T₀.filter (· < k)).card : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast card_image_truncMap_le_pow_activeVal Bstar hkm
    exact (Real.rpow_le_rpow_left_iff hq_gt1).mp (le_trans hlower htree)
  have hfilt_L₀ : T₀.filter (· < L₀) = activeValuations Bstar (L₀ - 1) :=
    activeValuations_filter_lt_eq Bstar hL₀_pos hL₀_le
  have hM_mem_L : M_star ∈ activeValuations Bstar (L₀ - 1) := Finset.max'_mem _ _
  have hM_le_Lsub : M_star ≤ L₀ - 1 :=
    (Finset.mem_Icc.mp (activeValuations_subset_Icc Bstar (L₀ - 1) hM_mem_L)).2
  have hM_lt_L₀ : M_star < L₀ := by omega
  have hM_le_m1 : M_star ≤ m - 1 := by omega
  have hM_lt_real : (M_star : ℝ) < δ₀ * (m : ℝ) := by
    by_contra hge
    push Not at hge
    have hceil_le : L₀ ≤ M_star := Nat.ceil_le.mpr hge
    omega
  have hsub_Icc : activeValuations Bstar (L₀ - 1) ⊆ Finset.Icc 0 M_star := fun a ha =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ a ha⟩
  have hcard_le : (activeValuations Bstar (L₀ - 1)).card ≤ M_star + 1 := by
    calc
      (activeValuations Bstar (L₀ - 1)).card ≤ (Finset.Icc 0 M_star).card :=
        Finset.card_le_card hsub_Icc
      _ = M_star + 1 := by simp
  have hdens_L₀ := hdens L₀ hL₀_pos hL₀_le
  rw [hfilt_L₀] at hdens_L₀
  have hcard_L₀_ge : (κ / 2) * (L₀ : ℝ) + 1 ≤ ((activeValuations Bstar (L₀ - 1)).card : ℝ) := by
    linarith only [hdens_L₀, hεB_m, hε_halfL]
  have hM_ge_halfL : (κ / 2) * (L₀ : ℝ) ≤ (M_star : ℝ) := by
    have hcast : ((activeValuations Bstar (L₀ - 1)).card : ℝ) ≤ (M_star : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith only [hcard_L₀_ge, hcast]
  have hM_ge_δ : (κ / 2) * δ₀ * (m : ℝ) ≤ (M_star : ℝ) := by
    have hmul : (κ / 2) * (δ₀ * (m : ℝ)) ≤ (κ / 2) * (L₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hL₀_ge_real (by linarith only [hκ])
    linarith only [hmul, hM_ge_halfL]
  have hM_pos : 1 ≤ M_star := by
    have hpos : (0 : ℝ) < (M_star : ℝ) := by
      have : (0 : ℝ) < (κ / 2) * δ₀ * (m : ℝ) := by positivity
      linarith only [this, hM_ge_δ]
    have : 0 < M_star := Nat.cast_pos.mp hpos
    omega
  have hA_eq : A₀ = activeValuations Bstar (L₀ - 1) := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_filter.mp ha with ⟨haI, hcond⟩
      have ha_le : a ≤ M_star := (Finset.mem_Icc.mp haI).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans ha_le hM_le_Lsub⟩, hcond⟩
    · intro ha
      rcases Finset.mem_filter.mp ha with ⟨_, hcond⟩
      have ha_le : a ≤ M_star := Finset.le_max' _ a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha_le⟩, hcond⟩
  have hM_mem_A : M_star ∈ A₀ := hA_eq ▸ hM_mem_L
  have hε_err : ε_B * (m : ℝ) / (M_star : ℝ) ≤ κ / 10 := by
    have hM_real_pos : (0 : ℝ) < (M_star : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hM_real_pos, hεB_m]
    have hmul : (κ / 10) * ((κ / 2) * δ₀ * (m : ℝ)) ≤ (κ / 10) * (M_star : ℝ) :=
      mul_le_mul_of_nonneg_left hM_ge_δ (by linarith only [hκ])
    have heq : (κ / 10) * ((κ / 2) * δ₀ * (m : ℝ)) = (κ ^ 2 * δ₀ / 20) * (m : ℝ) := by ring
    linarith only [hε_slack, hmul, heq]
  have hr0_le : 2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ r0Bound κ := by
    have : NeZero M_star := ⟨by omega⟩
    have hsub_img : (A₀.erase M_star).image (fun a : ℕ => (a : ZMod M_star)) ⊆
        A₀.image (fun a : ℕ => (a : ZMod M_star)) :=
      Finset.image_subset_image (Finset.erase_subset M_star A₀)
    have hinj : Set.InjOn (fun a : ℕ => (a : ZMod M_star)) (A₀.erase M_star : Set ℕ) := by
      intro a ha b hb hab
      have ha_lt : a < M_star := by
        have h1 := (Finset.mem_Icc.mp (activeValuations_subset_Icc Bstar M_star
          (Finset.mem_of_mem_erase ha))).2
        have h2 := (Finset.mem_erase.mp ha).1
        omega
      have hb_lt : b < M_star := by
        have h1 := (Finset.mem_Icc.mp (activeValuations_subset_Icc Bstar M_star
          (Finset.mem_of_mem_erase hb))).2
        have h2 := (Finset.mem_erase.mp hb).1
        omega
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
      exact hv
    have hmod_ge_nat : A₀.card - 1 ≤ (A₀.image (fun a : ℕ => (a : ZMod M_star))).card := by
      calc
        A₀.card - 1 = (A₀.erase M_star).card := (Finset.card_erase_of_mem hM_mem_A).symm
        _ = ((A₀.erase M_star).image (fun a : ℕ => (a : ZMod M_star))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (A₀.image (fun a : ℕ => (a : ZMod M_star))).card := Finset.card_le_card hsub_img
    have hA_card_ge1 : 1 ≤ A₀.card := Finset.card_pos.mpr ⟨M_star, hM_mem_A⟩
    have hmod_ge_real : (κ / 2) * (M_star : ℝ) ≤
        ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) := by
      have h1 : ((A₀.card - 1 : ℕ) : ℝ) ≤ ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) := by
        exact_mod_cast hmod_ge_nat
      rw [Nat.cast_sub hA_card_ge1, Nat.cast_one] at h1
      have hcard_A₀ : (κ / 2) * (L₀ : ℝ) + 1 ≤ (A₀.card : ℝ) := hA_eq ▸ hcard_L₀_ge
      have hML : (M_star : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hM_lt_L₀.le
      have hmul : (κ / 2) * (M_star : ℝ) ≤ (κ / 2) * (L₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hML (by linarith only [hκ])
      linarith only [h1, hcard_A₀, hmul]
    set r₀ : ℕ := 2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card
    have hmul_nat : r₀ * (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ 2 * M_star :=
      Nat.div_mul_le_self _ _
    have hmul_real : (r₀ : ℝ) * ((κ / 2) * (M_star : ℝ)) ≤ 2 * (M_star : ℝ) := by
      have h1 : (r₀ : ℝ) * ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) ≤
          2 * (M_star : ℝ) := by exact_mod_cast hmul_nat
      have h2 : (r₀ : ℝ) * ((κ / 2) * (M_star : ℝ)) ≤
          (r₀ : ℝ) * ((A₀.image (fun a : ℕ => (a : ZMod M_star))).card : ℝ) :=
        mul_le_mul_of_nonneg_left hmod_ge_real (Nat.cast_nonneg r₀)
      linarith only [h1, h2]
    have hM_real_pos : (0 : ℝ) < (M_star : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr0_κ : (r₀ : ℝ) * (κ / 2) ≤ 2 := by
      have : ((r₀ : ℝ) * (κ / 2)) * (M_star : ℝ) ≤ 2 * (M_star : ℝ) := by
        linarith only [hmul_real]
      exact le_of_mul_le_mul_right this hM_real_pos
    have hr0_div : (r₀ : ℝ) ≤ 4 / κ := by
      rw [le_div_iff₀ hκ]
      linarith only [hr0_κ]
    exact Nat.le_floor hr0_div
  exact ⟨hL₀_pos, hdens, hM_pos, hM_lt_L₀, hM_le_m1, hM_mem_A, hA_eq,
    hM_ge_δ, hM_lt_real, hε_err, hr0_le⟩

/-- **Unconditional Step 2–3 Core (`entropic_ring_step23_core`)**:
wires `tree_branching_card_bound_truncMap`, unconditional Kneser + Mann
(`kneser_mann_interval_lift`), `concrete_truncPoly_ratio_descent` directly on
`Bstar : Finset (TruncPoly F m)` (NO unit restriction!), `direct_affine_pureProd_dim_bound_of_sub`,
and `graded_slice_basis_contradiction`.
Produces `d ≥ 1`, `E : Subfield F`, `γ : Fˣ` with `2 * [E : ZMod p] ≤ d * [F : ZMod p]`,
`κ / 2 ≤ [E : ZMod p] / (d * [F : ZMod p])`, and
`isTwistedValuationTree d E γ (Nat.ceil (δ₀ * m)) Bstar`. -/
theorem entropic_ring_step23_core
    {p m : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (hm : 0 < m)
    (H : Submodule (ZMod p) (TruncPoly F m))
    (Bstar : Finset (TruncPoly F m))
    {η κ ε ε_H δ₀ : ℝ} {k₀ : ℕ}
    (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ₀ : 0 < δ₀)
    (hε_H : ε_H ≤ κ * η / 16)
    (hδ₀_small : (uMinFactor (Module.finrank (ZMod p) F) κ : ℝ) * δ₀ ≤ min (η / 8) (1 / 2))
    (hε_slack : ε * (m : ℝ) + 2 ≤ (κ ^ 2 * δ₀ / 20) * (m : ℝ))
    (hk₀_small : ((rTotBound (Module.finrank (ZMod p) F) κ * (2 * k₀) : ℕ) : ℝ) <
      (κ * η ^ 2 / 64) * (m : ℝ))
    (hH_upper : (Module.finrank (ZMod p) H : ℝ) ≤
      (1 - η / 2) * (Module.finrank (ZMod p) F : ℝ) * (m : ℝ))
    (hH_proj : ∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      κ * (Module.finrank (ZMod p) F : ℝ) * (r : ℝ) -
        ε_H * (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) ≤
        (Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) : ℝ))
    (hB_stab : ∀ b ∈ Bstar,
      Module.finrank (ZMod p) (H ⊔ mulSub b H : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) H ≤ k₀)
    (hB_card : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) ≤
        ((Bstar.image (truncMap hk)).card : ℝ)) :
    ∃ (d : ℕ) (E : Subfield F) (γ : Fˣ),
      1 ≤ d ∧
      2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤
        d * Module.finrank (ZMod p) F ∧
      κ / 2 ≤ (Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
        ((d : ℝ) * (Module.finrank (ZMod p) F : ℝ)) ∧
      isTwistedValuationTree d E γ (Nat.ceil (δ₀ * (m : ℝ))) Bstar := by
  classical
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  set f : ℕ := Module.finrank (ZMod p) F
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have huFac_ge2 : 2 ≤ uMinFactor f κ := by
    dsimp only [uMinFactor]
    have h1 : 2 ≤ 4 * r0Bound κ + 2 := by omega
    have h2 : 2 ≤ f * (4 * r0Bound κ + 2) := by
      calc 2 = 1 * 2 := (one_mul 2).symm
      _ ≤ f * (4 * r0Bound κ + 2) := Nat.mul_le_mul hf_pos h1
    omega
  have hδ₀_le_half : δ₀ ≤ 1 / 4 := by
    have h1 : (uMinFactor f κ : ℝ) * δ₀ ≤ 1 / 2 := le_trans hδ₀_small (min_le_right _ _)
    have h2 : (2 : ℝ) ≤ (uMinFactor f κ : ℝ) := by exact_mod_cast huFac_ge2
    nlinarith only [h1, h2, hδ₀]
  have hL₀_le_m : L₀ ≤ m := by
    refine Nat.ceil_le.mpr ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hδ₀_le_half, hm_nn]
  -- Extract active-valuation density and M_* bounds.
  obtain ⟨hL₀_pos, hdens, hM_pos, hM_lt_L₀, hM_le_m1, hM_mem_A, hA_eq,
    hM_ge_δ, hM_lt_real, hε_err, hr0_le⟩ :=
    activeVal_density_of_half_proj_card hm Bstar hκ hκ1 hδ₀ hL₀_le_m hε_slack hB_card
  set T₀ : Finset ℕ := activeValuations Bstar (m - 1)
  set ε_B : ℝ := ε + 1 / (m : ℝ)
  set M_star : ℕ := (activeValuations Bstar (L₀ - 1)).max' ⟨0, zero_mem_activeValuations Bstar (L₀ - 1)⟩
  set A₀ : Finset ℕ := activeValuations Bstar M_star
  -- Step 1: Prove existence of an admissible twisted tree by contradiction!
  have hex_adm : ∃ (d : ℕ) (E : Subfield F) (γ : Fˣ),
      isAdmissibleTreeParam d E ∧ isTwistedValuationTree d E γ L₀ Bstar := by
    by_contra hno
    push Not at hno
    have hmax : ∀ a ∈ activeValuations Bstar (L₀ - 1), a ≤ M_star := fun a ha =>
      Finset.le_max' _ a ha
    obtain ⟨hgen, hAvoid1⟩ :=
      directTree_avoidance_imp_addSubgroup_closure_top Bstar L₀ M_star hM_pos hM_lt_L₀ hmax hno
    have : NeZero M_star := ⟨by omega⟩
    have h0A₀ : 0 ∈ A₀ := zero_mem_activeValuations Bstar M_star
    have hA₀_le : ∀ a ∈ A₀, a ≤ M_star := fun a ha =>
      (Finset.mem_Icc.mp (activeValuations_subset_Icc Bstar M_star ha)).2
    have hA₀_sub_T₀ : A₀ ⊆ T₀ := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haI, hcond⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp haI).1, le_trans (Finset.mem_Icc.mp haI).2 hM_le_m1⟩,
          hcond⟩
    set r₀ : ℕ := 2 * M_star / (A₀.image (fun a : ℕ => (a : ZMod M_star))).card
    set r₁ : ℕ := Nat.ceil (3 / κ)
    set K_field : ℕ := (f - 1) * (8 * r₀ + 1)
    set u_field : ℕ := (f - 1) * ((4 * r₀ + 2) * M_star)
    set u_min : ℕ := u_field + (r₀ + r₁) * M_star
    set r_tot : ℕ := (2 * r₀ + 2 * r₁) + K_field
    have hAmod_pos : 0 < (A₀.image (fun a : ℕ => (a : ZMod M_star))).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, h0A₀, Nat.cast_zero⟩⟩
    have hAmod_le : (A₀.image (fun a : ℕ => (a : ZMod M_star))).card ≤ M_star :=
      (Finset.card_le_univ _).trans_eq (ZMod.card M_star)
    have hr₀_pos : 1 ≤ r₀ := (Nat.le_div_iff_mul_le hAmod_pos).mpr (by omega)
    have h2M_le_m : 2 * M_star ≤ m := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : (2 * M_star : ℝ) < (m : ℝ) := by
        have hM_real : (M_star : ℝ) < (1 / 4 : ℝ) * (m : ℝ) := by
          nlinarith only [hM_lt_real, hδ₀_le_half, hm_nn]
        linarith only [hM_real, hm_nn]
      exact_mod_cast h1.le
    have hN_pos : 1 ≤ m / M_star - 1 := by
      have hdiv : 2 ≤ m / M_star := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    -- Verify scale inequalities from hδ₀_small and hr0_le.
    have hu_bound : uMinFactor f κ * M_star ≤ m := by
      have h1 : (uMinFactor f κ : ℝ) * δ₀ ≤ 1 / 2 := le_trans hδ₀_small (min_le_right _ _)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h2 : ((uMinFactor f κ * M_star : ℕ) : ℝ) < (m : ℝ) := by
        push_cast
        have h3 : (uMinFactor f κ : ℝ) * (M_star : ℝ) <
            (uMinFactor f κ : ℝ) * (δ₀ * (m : ℝ)) :=
          mul_lt_mul_of_pos_left hM_lt_real (by positivity)
        nlinarith only [h1, h3, hm_pos]
      exact_mod_cast h2.le
    have hu_strict : ((uMinFactor f κ * M_star : ℕ) : ℝ) < (m : ℝ) := by
      have h1 : (uMinFactor f κ : ℝ) * δ₀ ≤ 1 / 2 := le_trans hδ₀_small (min_le_right _ _)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      push_cast
      have h3 : (uMinFactor f κ : ℝ) * (M_star : ℝ) <
          (uMinFactor f κ : ℝ) * (δ₀ * (m : ℝ)) :=
        mul_lt_mul_of_pos_left hM_lt_real (by positivity)
      nlinarith only [h1, h3, hm_pos]
    have hu_nat_lt : uMinFactor f κ * M_star < m := by exact_mod_cast hu_strict
    have hw_le_fac : (4 * r₀ + 2) * M_star ≤ uMinFactor f κ * M_star := by
      refine Nat.mul_le_mul_right M_star ?_
      dsimp only [uMinFactor]
      have h1 : 4 * r₀ + 2 ≤ 4 * r0Bound κ + 2 := by omega
      have h2 : 4 * r0Bound κ + 2 ≤ f * (4 * r0Bound κ + 2) := Nat.le_mul_of_pos_left _ hf_pos
      omega
    have hw_star : (4 * r₀ + 2) * M_star < m := lt_of_le_of_lt hw_le_fac hu_nat_lt
    have hu_min_le_fac : u_min ≤ uMinFactor f κ * M_star := by
      have h1 : u_min = ((f - 1) * (4 * r₀ + 2) + r₀ + r₁) * M_star := by
        dsimp only [u_min, u_field]; ring
      rw [h1]
      refine Nat.mul_le_mul_right M_star ?_
      dsimp only [uMinFactor, r1Bound]
      have hmul : (f - 1) * (4 * r₀ + 2) ≤ f * (4 * r0Bound κ + 2) :=
        Nat.mul_le_mul (Nat.sub_le f 1) (by omega)
      omega
    have hu_field_lt : u_field < m := lt_of_le_of_lt (Nat.le_add_right _ _)
      (lt_of_le_of_lt hu_min_le_fac hu_nat_lt)
    have h_umin_real : (u_min : ℝ) ≤ (η / 8) * (m : ℝ) := by
      have h1 : (uMinFactor f κ : ℝ) * δ₀ ≤ η / 8 := le_trans hδ₀_small (min_le_left _ _)
      have h2 : (u_min : ℝ) ≤ ((uMinFactor f κ * M_star : ℕ) : ℝ) := by
        exact_mod_cast hu_min_le_fac
      push_cast at h2
      have h3 : (uMinFactor f κ : ℝ) * (M_star : ℝ) ≤
          (uMinFactor f κ : ℝ) * (δ₀ * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hM_lt_real.le (Nat.cast_nonneg _)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [h1, h2, h3, hm_nn]
    -- Kneser + Mann interval lift.
    have hmod := kneser_iterated_mod_covering A₀ M_star hM_pos h0A₀ hgen
    have hcover_raw := cyclic_full_to_contiguous_interval A₀ M_star r₀ 0 hM_pos hr₀_pos
      h0A₀ hM_mem_A hA₀_le hmod
    have hcover : ∀ u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 1) * M_star), u ∈ sumsetPow (2 * r₀) A₀ := by
      intro u hu
      have hu' : u ∈ Finset.Icc (r₀ * M_star) ((r₀ + 0 + 1) * M_star) := by simpa only [add_zero] using hu
      simpa only [add_zero] using hcover_raw hu'
    have hDens_KM : ∀ J : ℕ, 1 ≤ J → J ≤ m / M_star - 1 →
        κ * (((J + 1) * M_star : ℕ) : ℝ) - ε_B * (m : ℝ) ≤
          ((T₀.filter (· < (J + 1) * M_star)).card : ℝ) := by
      intro J hJ1 hJN
      have hJ_le : (J + 1) * M_star ≤ m := by
        have h1 : J + 1 ≤ m / M_star := by omega
        exact (Nat.mul_le_mul_right M_star h1).trans (Nat.div_mul_le_self m M_star)
      have hJ_pos : 1 ≤ (J + 1) * M_star := by
        calc 1 = 1 * 1 := rfl
        _ ≤ (J + 1) * M_star := Nat.mul_le_mul (by omega) hM_pos
      exact hdens ((J + 1) * M_star) hJ_pos hJ_le
    have hKM := kneser_mann_interval_lift A₀ T₀ M_star m κ ε_B hM_pos hN_pos hκ hε_err
      hA₀_sub_T₀ h0A₀ hM_mem_A hA₀_le hgen hDens_KM
    -- Ratio-subfield descent directly on Bstar, killing Case (a) via hAvoid1.
    have hL34 := concrete_truncPoly_ratio_descent (K := ZMod p) Bstar M_star r₀ hM_pos
      hw_star hu_field_lt hcover
    dsimp only at hL34
    have ⟨g_base, e_base, hg_base_mem, hg_base_zero, hg_base_lead⟩ :
        ∃ (g : Fin f → TruncPoly F m) (e : Module.Basis (Fin f) (ZMod p) F),
          (∀ i, g i ∈ pureProdSetBounded Bstar M_star K_field u_field) ∧
          (∀ i, ∀ j : Fin m, j.1 < u_field → (g i).coeff j = 0) ∧
          (∀ i, (g i).coeff ⟨u_field, hu_field_lt⟩ = e i) := by
      rcases hL34 with ⟨hE_ne, γ, htree⟩ | ⟨_, hbasis⟩
      · exact absurd htree (hAvoid1 _ hE_ne γ)
      · exact hbasis
    -- Build shifted bases at every u' ∈ [u_min, m) with cost ≤ r_tot * (2 * k₀).
    have hg_all : ∀ u' : ℕ, (hu' : u' ∈ Finset.Ico u_min m) →
        ∃ (g : Fin f → TruncPoly F m) (e : Module.Basis (Fin f) (ZMod p) F),
          (∀ i, ∀ j : Fin m, j.1 < u' → (g i).coeff j = 0) ∧
          (∀ i, (g i).coeff ⟨u', (Finset.mem_Ico.mp hu').2⟩ = e i) ∧
          (∀ i, Module.finrank (ZMod p) (H ⊔ mulSub (g i) H : Submodule (ZMod p) (TruncPoly F m)) -
            Module.finrank (ZMod p) H ≤ r_tot * (2 * k₀)) := by
      intro u' hu'
      rcases Finset.mem_Ico.mp hu' with ⟨hu'_lo, hu'_lt⟩
      set u : ℕ := u' - u_field
      have hu_lo : (r₀ + r₁) * M_star ≤ u := by dsimp only [u, u_min] at *; omega
      have hu_lt : u < m := by omega
      have hu_add : u + u_field = u' := by dsimp only [u, u_min] at *; omega
      have hu_sumset : u ∈ sumsetPow (2 * r₀ + 2 * r₁) T₀ := hKM u hu_lo hu_lt
      have hm1_lt : m - 1 < m := by omega
      obtain ⟨h_u, hh_u_mem⟩ := pureProdSetBounded_nonempty_of_mem_sumsetPow hm1_lt hu_sumset
      have hh_u_zero : ∀ j : Fin m, j.1 < u → h_u.coeff j = 0 := pureProdSetBounded_coeff_zero hh_u_mem
      have hα_ne : h_u.coeff ⟨u, hu_lt⟩ ≠ 0 := pureProdSetBounded_coeff_ne_zero hh_u_mem hu_lt
      let α_u : Fˣ := Units.mk0 (h_u.coeff ⟨u, hu_lt⟩) hα_ne
      let e' : Module.Basis (Fin f) (ZMod p) F := e_base.map (mulUnitLinearEquiv (K := ZMod p) α_u)
      refine ⟨fun i => h_u * g_base i, e', ?_, ?_, ?_⟩
      · intro i j hj
        rw [← hu_add] at hj
        exact coeff_mul_eq_zero_of_lower_zero hh_u_zero (hg_base_zero i) j hj
      · intro i
        have hsum_lt : (⟨u, hu_lt⟩ : Fin m).1 + (⟨u_field, hu_field_lt⟩ : Fin m).1 < m := by
          dsimp only; omega
        have hidx : (⟨u', hu'_lt⟩ : Fin m) = ⟨u + u_field, hsum_lt⟩ := Fin.ext hu_add.symm
        rw [hidx]
        have hlead := coeff_mul_lead_of_lower_zero (s := ⟨u, hu_lt⟩) (k := ⟨u_field, hu_field_lt⟩)
          hh_u_zero (hg_base_zero i) hsum_lt
        rw [hlead, hg_base_lead i]
        rfl
      · intro i
        have hgi_m1 : g_base i ∈ pureProdSetBounded Bstar (m - 1) K_field u_field :=
          pureProdSetBounded_mono_bound hM_le_m1 (hg_base_mem i)
        have hprod_mem : h_u * g_base i ∈ pureProdSetBounded Bstar (m - 1) r_tot u' := by
          rw [← hu_add]
          exact pureProdSetBounded_mul hh_u_mem hgi_m1
        exact direct_affine_pureProd_dim_bound_of_sub H Bstar k₀ (m - 1) r_tot u' hB_stab hprod_mem
    -- Step 3: Codimension and prefix slice sums on H, then graded_slice_basis_contradiction!
    have h_codim : (η / 2) * (f : ℝ) * (m : ℝ) ≤
        ∑ t : Fin m, ((f - Module.finrank (ZMod p) (sliceSub H t) : ℕ) : ℝ) := by
      have hsum_eq :
          ∑ t : Fin m, ((f - Module.finrank (ZMod p) (sliceSub H t) : ℕ) : ℝ) =
            (m : ℝ) * (f : ℝ) - (Module.finrank (ZMod p) H : ℝ) := by
        have hcast_each : ∀ t : Fin m,
            ((f - Module.finrank (ZMod p) (sliceSub H t) : ℕ) : ℝ) =
              (f : ℝ) - (Module.finrank (ZMod p) (sliceSub H t) : ℝ) := fun t =>
          Nat.cast_sub (Submodule.finrank_le (sliceSub H t))
        simp_rw [hcast_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        congr 1
        have htel : (Module.finrank (ZMod p) H : ℝ) =
            ((∑ t : Fin m, Module.finrank (ZMod p) (sliceSub H t) : ℕ) : ℝ) := by
          exact_mod_cast finrank_eq_sum_slice_finrank H
        rw [Nat.cast_sum] at htel
        exact htel.symm
      rw [hsum_eq]
      linarith only [hH_upper]
    have h_frostman : ∀ r : ℕ, r ≤ m → (η / 8) * (m : ℝ) ≤ (r : ℝ) →
        κ * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ) ≤
          ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r),
            (Module.finrank (ZMod p) (sliceSub H s) : ℝ) := by
      intro r hr hr_ge
      have hp := hH_proj r hr hr_ge
      have hsum_eq : Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r),
            Module.finrank (ZMod p) (sliceSub H s) := by
        rw [finrank_proj_eq_sum_slice_finrank H r hr]
        refine Finset.sum_bij (fun j _ => (⟨j.1, lt_of_lt_of_le j.2 hr⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin m => x.1) h)
        · intro s hs; exact ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hsum_eq, Nat.cast_sum] at hp
      exact hp
    have hcontra := graded_slice_basis_contradiction H u_min (r_tot * (2 * k₀)) hm η κ ε_H
      hη hκ.le hε_H h_umin_real h_codim h_frostman hg_all
    have hr_tot_le : r_tot ≤ rTotBound f κ := by
      dsimp only [r_tot, K_field, rTotBound, r1Bound]
      have h1 : (f - 1) * (8 * r₀ + 1) ≤ (f - 1) * (8 * r0Bound κ + 1) :=
        Nat.mul_le_mul_left (f - 1) (by omega)
      omega
    have hstep_le : ((r_tot * (2 * k₀) : ℕ) : ℝ) ≤
        ((rTotBound f κ * (2 * k₀) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (2 * k₀) hr_tot_le
    linarith only [hcontra, hstep_le, hk₀_small]
  -- Step 2: Unpack the admissible twisted tree and deduce κ / 2 ≤ e / (d * f)!
  obtain ⟨d, E, γ, hadm, htree⟩ := hex_adm
  obtain ⟨hd1, h2ef⟩ := (isAdmissibleTreeParam_iff_finrank_zmod p d E).mp hadm
  have hε_halfL : ε * (m : ℝ) + 2 ≤ (κ / 2) * (L₀ : ℝ) := by
    have hL₀_ge : δ₀ * (m : ℝ) ≤ (L₀ : ℝ) := Nat.le_ceil _
    have h1 : κ ^ 2 / 20 ≤ κ / 2 := by nlinarith only [hκ, hκ1]
    have h2 : (κ ^ 2 * δ₀ / 20) * (m : ℝ) ≤ (κ / 2) * (δ₀ * (m : ℝ)) := by
      have : 0 ≤ δ₀ * (m : ℝ) := mul_nonneg hδ₀.le (Nat.cast_nonneg m)
      nlinarith only [h1, this]
    have h3 : (κ / 2) * (δ₀ * (m : ℝ)) ≤ (κ / 2) * (L₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hL₀_ge (by linarith only [hκ])
    linarith only [hε_slack, h2, h3]
  have hdim_lb := twistedTree_effective_dim_ge_half_kappa p hd1 E γ hL₀_pos hL₀_le_m
    Bstar htree (hB_card L₀ hL₀_le_m hL₀_pos) hε_halfL
  exact ⟨d, E, γ, hd1, h2ef, hdim_lb, htree⟩

end EntropicRingStep23Core

/-! ### Section 3: Theorem 1.4(b) (All Primes `p ≥ 2` and Characteristic `2`) -/

section Theorem14b

/-- Explicit truncation-depth constant `δ₀(f, η, κ)` for Theorem 1.4(b)-(c). -/
noncomputable def entropicDelta0 (f : ℕ) (η κ : ℝ) : ℝ :=
  min (η / 8) (1 / 2) / (uMinFactor f κ : ℝ)

/-- Explicit entropic expansion threshold constant `c(f, C_pfr, η, κ)` for Theorem 1.4(b)-(c). -/
noncomputable def entropicC (f : ℕ) (C_pfr η κ : ℝ) : ℝ :=
  min (κ * η / (64 * C_pfr))
    (κ * η ^ 2 / (256 * (f : ℝ) * (rTotBound f κ : ℝ) * (2 + 2 * C_pfr)))

lemma uMinFactor_pos {f : ℕ} (hf : 1 ≤ f) (κ : ℝ) : 1 ≤ uMinFactor f κ := by
  dsimp only [uMinFactor]
  have h1 : 2 ≤ 4 * r0Bound κ + 2 := by omega
  have h2 : 2 ≤ f * (4 * r0Bound κ + 2) := by
    calc 2 = 1 * 2 := (one_mul 2).symm
    _ ≤ f * (4 * r0Bound κ + 2) := Nat.mul_le_mul hf h1
  omega

lemma rTotBound_pos (f : ℕ) {κ : ℝ} (hκ : 0 < κ) : 1 ≤ rTotBound f κ := by
  dsimp only [rTotBound, r1Bound]
  have hpos : (0 : ℝ) < 3 / κ := div_pos (by norm_num) hκ
  have hceil : 0 < Nat.ceil (3 / κ) := Nat.cast_pos.mp (lt_of_lt_of_le hpos (Nat.le_ceil _))
  omega

lemma entropicDelta0_pos {f : ℕ} (hf : 1 ≤ f) {η κ : ℝ} (hη : 0 < η) :
    0 < entropicDelta0 f η κ := by
  dsimp only [entropicDelta0]
  have hnum : 0 < min (η / 8) (1 / 2) := lt_min (by linarith only [hη]) (by norm_num)
  have hden : (0 : ℝ) < (uMinFactor f κ : ℝ) := Nat.cast_pos.mpr (uMinFactor_pos hf κ)
  exact div_pos hnum hden

lemma entropicDelta0_mul_uMinFactor {f : ℕ} (hf : 1 ≤ f) (η κ : ℝ) :
    (uMinFactor f κ : ℝ) * entropicDelta0 f η κ = min (η / 8) (1 / 2) := by
  dsimp only [entropicDelta0]
  have hden : (uMinFactor f κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := uMinFactor_pos hf κ; omega)
  exact mul_div_cancel₀ _ hden

lemma entropicC_pos {f : ℕ} (hf : 1 ≤ f) {C_pfr η κ : ℝ}
    (hC : 0 < C_pfr) (hη : 0 < η) (hκ : 0 < κ) :
    0 < entropicC f C_pfr η κ := by
  dsimp only [entropicC]
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (rTotBound f κ : ℝ) := Nat.cast_pos.mpr (rTotBound_pos f hκ)
  exact lt_min (by positivity) (by positivity)

/-- Shared PFR-to-Step23 wiring helper: given any `ZMod p`-submodule `H` and uniform `U` on `H`
with `d[X ; μ # U ; μU] ≤ C_pfr * Δ`, derives `hH_upper`, `hH_proj`, `hε_H`, and `hk₀_small`
for `entropic_ring_step23_core`. -/
lemma pfr_submodule_to_step23_bounds
    {Ω ΩU F : Type*} {p m : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace ΩU]
    {μ : Measure Ω} {μU : Measure ΩU} [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [Fact p.Prime] [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m)
    {X : Ω → TruncPoly F m} {U : ΩU → TruncPoly F m}
    (hX : Measurable X) (hU : Measurable U)
    (H : Submodule (ZMod p) (TruncPoly F m)) (hUnif : IsUniform (H : Set (TruncPoly F m)) U μU)
    {C_pfr η κ ε Δ : ℝ} (hC : 0 < C_pfr) (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε_slack : ε * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 (Module.finrank (ZMod p) F) η κ / 20) * (m : ℝ))
    (hX_ent : H[X ; μ] ≤ (1 - η) * (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)))
    (hΔ_le : Δ ≤ entropicC (Module.finrank (ZMod p) F) C_pfr η κ *
      (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hd_XU : d[X ; μ # U ; μU] ≤ C_pfr * Δ) :
    let f := Module.finrank (ZMod p) F
    let ε_H := ε + 2 * C_pfr * Δ / ((f : ℝ) * (m : ℝ) * log p)
    let k₀ := Nat.floor ((2 + 2 * C_pfr) * Δ / log p)
    0 ≤ Δ ∧
    ε_H ≤ κ * η / 16 ∧
    ((rTotBound f κ * (2 * k₀) : ℕ) : ℝ) < (κ * η ^ 2 / 64) * (m : ℝ) ∧
    (Module.finrank (ZMod p) H : ℝ) ≤ (1 - η / 2) * (f : ℝ) * (m : ℝ) ∧
    (∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      κ * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ) ≤
        (Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) : ℝ)) := by
  intro f ε_H k₀
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp_pos : 0 < log (p : ℝ) := Real.log_pos hp_gt1
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have hf_real_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfm_log_pos : 0 < (f : ℝ) * (m : ℝ) * log (p : ℝ) := by positivity
  have hd_nn : 0 ≤ d[X ; μ # U ; μU] := rdist_nonneg hX hU
  have hΔ_nn : 0 ≤ Δ := by nlinarith only [hd_nn, hd_XU, hC]
  -- Bound Δ from both branches of entropicC.
  have hΔ_b1 : Δ ≤ (κ * η / (64 * C_pfr)) * (f : ℝ) * (m : ℝ) * log (p : ℝ) := by
    have h1 : entropicC f C_pfr η κ ≤ κ * η / (64 * C_pfr) := min_le_left _ _
    have h2 : entropicC f C_pfr η κ * ((f : ℝ) * (m : ℝ) * log (p : ℝ)) ≤
        (κ * η / (64 * C_pfr)) * ((f : ℝ) * (m : ℝ) * log (p : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 hfm_log_pos.le
    linarith only [hΔ_le, h2]
  have hΔ_b2 : Δ ≤
      (κ * η ^ 2 / (256 * (f : ℝ) * (rTotBound f κ : ℝ) * (2 + 2 * C_pfr))) *
        (f : ℝ) * (m : ℝ) * log (p : ℝ) := by
    have h1 : entropicC f C_pfr η κ ≤
        κ * η ^ 2 / (256 * (f : ℝ) * (rTotBound f κ : ℝ) * (2 + 2 * C_pfr)) := min_le_right _ _
    have h2 : entropicC f C_pfr η κ * ((f : ℝ) * (m : ℝ) * log (p : ℝ)) ≤
        (κ * η ^ 2 / (256 * (f : ℝ) * (rTotBound f κ : ℝ) * (2 + 2 * C_pfr))) *
          ((f : ℝ) * (m : ℝ) * log (p : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 hfm_log_pos.le
    linarith only [hΔ_le, h2]
  -- 1. Bound 2 * C_pfr * Δ / (f * m * log p) ≤ κ * η / 32 and ε ≤ κ * η / 32.
  have hterm2 : 2 * C_pfr * Δ / ((f : ℝ) * (m : ℝ) * log (p : ℝ)) ≤ κ * η / 32 := by
    rw [div_le_iff₀ hfm_log_pos]
    have hmul : 2 * C_pfr * Δ ≤
        2 * C_pfr * ((κ * η / (64 * C_pfr)) * (f : ℝ) * (m : ℝ) * log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hΔ_b1 (by linarith only [hC])
    have heq : 2 * C_pfr * ((κ * η / (64 * C_pfr)) * (f : ℝ) * (m : ℝ) * log (p : ℝ)) =
        (κ * η / 32) * ((f : ℝ) * (m : ℝ) * log (p : ℝ)) := by
      field_simp [hC.ne']
      ring
    linarith only [hmul, heq]
  have hε_le : ε ≤ κ * η / 32 := by
    have hδ_le : entropicDelta0 f η κ ≤ η / 8 := by
      have h1 := entropicDelta0_mul_uMinFactor hf_pos η κ
      have h2 : min (η / 8) (1 / 2) ≤ η / 8 := min_le_left _ _
      have h3 : (1 : ℝ) ≤ (uMinFactor f κ : ℝ) := by exact_mod_cast uMinFactor_pos hf_pos κ
      have h4 : 0 < entropicDelta0 f η κ := entropicDelta0_pos hf_pos hη
      nlinarith only [h1, h2, h3, h4]
    have h5 : κ ^ 2 * entropicDelta0 f η κ / 20 ≤ κ * η / 32 := by
      have hκ2 : κ ^ 2 ≤ κ := by nlinarith only [hκ, hκ1]
      have hδ0 : 0 ≤ entropicDelta0 f η κ := (entropicDelta0_pos hf_pos hη).le
      nlinarith only [hκ, hκ2, hδ_le, hδ0, hη]
    have h6 : ε * (m : ℝ) ≤ (κ * η / 32) * (m : ℝ) := by
      nlinarith only [hε_slack, h5, hm_real_pos]
    exact le_of_mul_le_mul_right h6 hm_real_pos
  have hε_H_le : ε_H ≤ κ * η / 16 := by
    dsimp only [ε_H]
    linarith only [hε_le, hterm2]
  -- 2. Bound rTotBound f κ * (2 * k₀) < (κ * η^2 / 64) * m.
  have hk₀_small : ((rTotBound f κ * (2 * k₀) : ℕ) : ℝ) < (κ * η ^ 2 / 64) * (m : ℝ) := by
    have hr_pos : (0 : ℝ) < (rTotBound f κ : ℝ) := Nat.cast_pos.mpr (rTotBound_pos f hκ)
    have h2C_pos : (0 : ℝ) < 2 + 2 * C_pfr := by linarith only [hC]
    have hk₀_le : (k₀ : ℝ) ≤ (2 + 2 * C_pfr) * Δ / log (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hΔ_simp : (2 + 2 * C_pfr) * Δ / log (p : ℝ) ≤
        (κ * η ^ 2 / (256 * (rTotBound f κ : ℝ))) * (m : ℝ) := by
      rw [div_le_iff₀ hlogp_pos]
      have hmul : (2 + 2 * C_pfr) * Δ ≤
          (2 + 2 * C_pfr) *
            ((κ * η ^ 2 / (256 * (f : ℝ) * (rTotBound f κ : ℝ) * (2 + 2 * C_pfr))) *
              (f : ℝ) * (m : ℝ) * log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hΔ_b2 h2C_pos.le
      have heq : (2 + 2 * C_pfr) *
          ((κ * η ^ 2 / (256 * (f : ℝ) * (rTotBound f κ : ℝ) * (2 + 2 * C_pfr))) *
            (f : ℝ) * (m : ℝ) * log (p : ℝ)) =
          (κ * η ^ 2 / (256 * (rTotBound f κ : ℝ))) * (m : ℝ) * log (p : ℝ) := by
        field_simp [hf_real_pos.ne', hr_pos.ne', h2C_pos.ne']
      linarith only [hmul, heq]
    have hprod_le : (rTotBound f κ : ℝ) * (2 * (k₀ : ℝ)) ≤ (κ * η ^ 2 / 128) * (m : ℝ) := by
      have h1 : (rTotBound f κ : ℝ) * (2 * (k₀ : ℝ)) ≤
          (rTotBound f κ : ℝ) * (2 * ((κ * η ^ 2 / (256 * (rTotBound f κ : ℝ))) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hk₀_le, hΔ_simp]) hr_pos.le
      have heq : (rTotBound f κ : ℝ) * (2 * ((κ * η ^ 2 / (256 * (rTotBound f κ : ℝ))) * (m : ℝ))) =
          (κ * η ^ 2 / 128) * (m : ℝ) := by
        field_simp [hr_pos.ne']
        ring
      linarith only [h1, heq]
    have hpos_rhs : 0 < (κ * η ^ 2 / 128) * (m : ℝ) := by positivity
    push_cast
    linarith only [hprod_le, hpos_rhs]
  -- 3. Upper bound on finrank H.
  have hH_upper : (Module.finrank (ZMod p) H : ℝ) ≤ (1 - η / 2) * (f : ℝ) * (m : ℝ) := by
    have hU_ent : H[U ; μU] = (Module.finrank (ZMod p) H : ℝ) * log (p : ℝ) := by
      rw [hUnif.entropy_eq' (Set.toFinite _) hU, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
        natCard_submodule_eq_pow_finrank, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hdiff : |H[X ; μ] - H[U ; μU]| ≤ 2 * d[X ; μ # U ; μU] := diff_ent_le_rdist hX hU
    have hU_le : H[U ; μU] ≤ H[X ; μ] + 2 * d[X ; μ # U ; μU] := by
      have := neg_le_of_abs_le hdiff
      linarith only [this]
    have h2CΔ : 2 * C_pfr * Δ ≤ (η / 2) * ((f : ℝ) * (m : ℝ) * log (p : ℝ)) := by
      have h1 : 2 * C_pfr * Δ ≤ (κ * η / 32) * ((f : ℝ) * (m : ℝ) * log (p : ℝ)) :=
        (div_le_iff₀ hfm_log_pos).mp hterm2
      have h2 : κ * η / 32 ≤ η / 2 := by nlinarith only [hκ, hκ1, hη]
      nlinarith only [h1, h2, hfm_log_pos]
    have hmul : (Module.finrank (ZMod p) H : ℝ) * log (p : ℝ) ≤
        ((1 - η / 2) * (f : ℝ) * (m : ℝ)) * log (p : ℝ) := by
      rw [← hU_ent]
      linarith only [hU_le, hX_ent, hd_XU, h2CΔ]
    exact le_of_mul_le_mul_right hmul hlogp_pos
  -- 4. All-scale projection lower bound on H.
  have hH_proj : ∀ (r : ℕ) (hr : r ≤ m), (η / 8) * (m : ℝ) ≤ (r : ℝ) →
      κ * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ) ≤
        (Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) : ℝ) := by
    intro r hr hr_ge
    have hr1 : 1 ≤ r := by
      have hpos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
      have : 0 < r := Nat.cast_pos.mp hpos
      omega
    have hproj := projTrunc_submodule_finrank_ge (μ := μ) (μU := μU) hr H hX hU hUnif
    have hfr := frostman_entropy_lower_bound_prime (μ := μ) (p := p) hr hX (hfrost r hr hr1)
    have hεH_expand : ε_H * (f : ℝ) * (m : ℝ) * log (p : ℝ) =
        ε * (f : ℝ) * (m : ℝ) * log (p : ℝ) + 2 * C_pfr * Δ := by
      dsimp only [ε_H]
      have : 2 * C_pfr * Δ / ((f : ℝ) * (m : ℝ) * log (p : ℝ)) *
          ((f : ℝ) * (m : ℝ) * log (p : ℝ)) = 2 * C_pfr * Δ :=
        div_mul_cancel₀ _ hfm_log_pos.ne'
      linarith only [this, add_mul ε (2 * C_pfr * Δ / ((f : ℝ) * (m : ℝ) * log (p : ℝ)))
        ((f : ℝ) * (m : ℝ) * log (p : ℝ))]
    have hmul : (κ * (f : ℝ) * (r : ℝ) - ε_H * (f : ℝ) * (m : ℝ)) * log (p : ℝ) ≤
        (Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) : ℝ) * log (p : ℝ) := by
      have h1 : (κ * (r : ℝ) - ε * (m : ℝ)) * (f : ℝ) * log (p : ℝ) =
          κ * (f : ℝ) * (r : ℝ) * log (p : ℝ) - ε * (f : ℝ) * (m : ℝ) * log (p : ℝ) := by ring
      linarith only [hproj, hfr, hd_XU, hεH_expand, h1]
    exact le_of_mul_le_mul_right hmul hlogp_pos
  exact ⟨hΔ_nn, hε_H_le, hk₀_small, hH_upper, hH_proj⟩

/-- Shared Theorem 1.4(b) engine from any PFR submodule `(H, U, d[X # U] ≤ C_pfr * Δ)`. -/
lemma theorem1_4b_of_pfr_submodule
    {Ω ΩU F : Type*} {p m : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace ΩU]
    {μ : Measure Ω} {μU : Measure ΩU} [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [Fact p.Prime] [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m)
    {X Y Z : Ω → TruncPoly F m} {U : ΩU → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hU : Measurable U)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    (H : Submodule (ZMod p) (TruncPoly F m)) (hUnif : IsUniform (H : Set (TruncPoly F m)) U μU)
    {C_pfr η κ ε Δ : ℝ} (hC : 0 < C_pfr) (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε_slack : ε * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 (Module.finrank (ZMod p) F) η κ / 20) * (m : ℝ))
    (hX_ent : H[X ; μ] ≤ (1 - η) * (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)))
    (hΔ_le : Δ ≤ entropicC (Module.finrank (ZMod p) F) C_pfr η κ *
      (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hd_XU : d[X ; μ # U ; μU] ≤ C_pfr * Δ)
    (hmul : H[X + Y * Z ; μ] - H[X ; μ] ≤ Δ) :
    ∃ (Bstar : Finset (TruncPoly F m)) (d : ℕ) (E : Subfield F) (γ : Fˣ),
      (1 : ℝ) / 2 ≤ (μ.map X).real (Bstar : Set (TruncPoly F m)) ∧
      (∀ b ∈ Bstar, 0 < (μ.map X).real {b}) ∧
      1 ≤ d ∧
      2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤ d * Module.finrank (ZMod p) F ∧
      κ / 2 ≤ (Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
        ((d : ℝ) * (Module.finrank (ZMod p) F : ℝ)) ∧
      isTwistedValuationTree d E γ
        (Nat.ceil (entropicDelta0 (Module.finrank (ZMod p) F) η κ * (m : ℝ))) Bstar := by
  set f := Module.finrank (ZMod p) F
  set δ₀ := entropicDelta0 f η κ
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have hlogp_pos : 0 < log (p : ℝ) := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨_, hε_H, hk₀_small, hH_upper, hH_proj⟩ :=
    pfr_submodule_to_step23_bounds hm hX hU H hUnif hC hη hκ hκ1 hε_slack hX_ent hfrost hΔ_le hd_XU
  obtain ⟨Bstar, hmass, hsupp, hgood⟩ :=
    markov_half_mass_good_multipliers hX hY hZ hind hYX hmul
  set k₀ : ℕ := Nat.floor ((2 + 2 * C_pfr) * Δ / log (p : ℝ))
  have hB_stab : ∀ b ∈ Bstar,
      Module.finrank (ZMod p) (H ⊔ mulSub b H : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) H ≤ k₀ := by
    intro b hb
    have hindXZ : IndepFun X Z μ := hind.indepFun (by decide : (0 : Fin 3) ≠ 2)
    have hst := entropic_approx_stabilizer_finrank_bound H b hX hU hUnif
      hindXZ (IdentDistrib.refl hX.aemeasurable) hZX
    have hgb := hgood b hb
    have hle_real : ((Module.finrank (ZMod p)
        (H ⊔ mulSub (F := ZMod p) b H : Submodule (ZMod p) (TruncPoly F m)) -
          Module.finrank (ZMod p) H : ℕ) : ℝ) ≤ (2 + 2 * C_pfr) * Δ / log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]
      linarith only [hst, hgb, hd_XU]
    exact Nat.le_floor hle_real
  have hB_card : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) ≤
        ((Bstar.image (truncMap hk)).card : ℝ) := fun k hk hk1 =>
    frostman_half_mass_proj_card_lower hk hX Bstar hmass (hfrost k hk hk1)
  obtain ⟨d, E, γ, hd1, h2ef, hdim, htree⟩ :=
    entropic_ring_step23_core hm H Bstar hη hκ hκ1 (entropicDelta0_pos hf_pos hη)
      hε_H (le_of_eq (entropicDelta0_mul_uMinFactor hf_pos η κ))
      hε_slack hk₀_small hH_upper hH_proj hB_stab hB_card
  exact ⟨Bstar, d, E, γ, hmass, hsupp, hd1, h2ef, hdim, htree⟩

/-- **Theorem 1.4(b) (Entropic Approximate-Subring Classification, All Primes `p ≥ 2`)**:
with `C_p = 64 p^3`, `σ_p = 2` (unconditional via `truncPoly_entropic_pfr_all_primes`,
`markov_half_mass_good_multipliers`, `entropic_approx_stabilizer_finrank_bound`,
`projTrunc_submodule_finrank_ge`, `frostman_entropy_lower_bound_prime`,
`frostman_half_mass_proj_card_lower`, and `entropic_ring_step23_core`). -/
theorem theorem1_4b_entropic_approx_subring_classification
    {Ω : Type uΩ} {F : Type uF} {p m : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fact p.Prime] [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m)
    {X Y Z : Ω → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    {η κ ε : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε_slack : ε * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 (Module.finrank (ZMod p) F) η κ / 20) * (m : ℝ))
    (hX_ent : H[X ; μ] ≤ (1 - η) * (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)))
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      entropicC (Module.finrank (ZMod p) F) (2 * (64 * (p : ℝ) ^ 3)) η κ *
        (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hmul : H[X + Y * Z ; μ] - H[X ; μ] ≤
      entropicC (Module.finrank (ZMod p) F) (2 * (64 * (p : ℝ) ^ 3)) η κ *
        (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p) :
    ∃ (Bstar : Finset (TruncPoly F m)) (d : ℕ) (E : Subfield F) (γ : Fˣ),
      (1 : ℝ) / 2 ≤ (μ.map X).real (Bstar : Set (TruncPoly F m)) ∧
      (∀ b ∈ Bstar, 0 < (μ.map X).real {b}) ∧
      1 ≤ d ∧
      2 * Module.finrank (ZMod p) (subfieldSubalgebra p E) ≤ d * Module.finrank (ZMod p) F ∧
      κ / 2 ≤ (Module.finrank (ZMod p) (subfieldSubalgebra p E) : ℝ) /
        ((d : ℝ) * (Module.finrank (ZMod p) F : ℝ)) ∧
      isTwistedValuationTree d E γ
        (Nat.ceil (entropicDelta0 (Module.finrank (ZMod p) F) η κ * (m : ℝ))) Bstar := by
  have hCp_pos : (0 : ℝ) < 2 * (64 * (p : ℝ) ^ 3) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, hd_XU⟩ :=
    truncPoly_entropic_pfr_all_primes hX hY
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 1)) hYX.symm hadd
  exact theorem1_4b_of_pfr_submodule hm hX hY hZ hU_meas hind hYX hZX H hUnif
    hCp_pos hη hκ hκ1 hε_slack hX_ent hfrost le_rfl hd_XU hmul

/-- **Theorem 1.4(b) Characteristic-2 Specialization** (`p = 2`, `C_2 = 6`, `σ_2 = 1`,
unconditional via `truncPoly_entropic_pfr_char2`). -/
theorem theorem1_4b_entropic_approx_subring_classification_char2
    {Ω : Type uΩ} {F : Type uF} {m : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m)
    {X Y Z : Ω → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    {η κ ε : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε_slack : ε * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 (Module.finrank (ZMod 2) F) η κ / 20) * (m : ℝ))
    (hX_ent : H[X ; μ] ≤ (1 - η) * (Module.finrank (ZMod 2) F : ℝ) * (m : ℝ) * log 2)
    (hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)))
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      entropicC (Module.finrank (ZMod 2) F) 6 η κ *
        (Module.finrank (ZMod 2) F : ℝ) * (m : ℝ) * log 2)
    (hmul : H[X + Y * Z ; μ] - H[X ; μ] ≤
      entropicC (Module.finrank (ZMod 2) F) 6 η κ *
        (Module.finrank (ZMod 2) F : ℝ) * (m : ℝ) * log 2) :
    ∃ (Bstar : Finset (TruncPoly F m)) (d : ℕ) (E : Subfield F) (γ : Fˣ),
      (1 : ℝ) / 2 ≤ (μ.map X).real (Bstar : Set (TruncPoly F m)) ∧
      (∀ b ∈ Bstar, 0 < (μ.map X).real {b}) ∧
      1 ≤ d ∧
      2 * Module.finrank (ZMod 2) (subfieldSubalgebra 2 E) ≤ d * Module.finrank (ZMod 2) F ∧
      κ / 2 ≤ (Module.finrank (ZMod 2) (subfieldSubalgebra 2 E) : ℝ) /
        ((d : ℝ) * (Module.finrank (ZMod 2) F : ℝ)) ∧
      isTwistedValuationTree d E γ
        (Nat.ceil (entropicDelta0 (Module.finrank (ZMod 2) F) η κ * (m : ℝ))) Bstar := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, hd_XU⟩ :=
    truncPoly_entropic_pfr_char2 hX hY
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 1)) hYX.symm hadd
  exact theorem1_4b_of_pfr_submodule (p := 2) hm hX hY hZ hU_meas hind hYX hZX H hUnif
    (by norm_num) hη hκ hκ1 hε_slack (by simpa using hX_ent) hfrost
    (by simp) hd_XU (by simpa using hmul)

end Theorem14b

/-! ### Section 4: Theorem 1.4(c) — Unconditional Generator-Escaped Ring Expansion -/

section Theorem14cGeneratorEscaped

/-- **Theorem 1.4(c) (Generator-Escaped Entropic Ring Expansion, ZERO Twisted-Tree Hypothesis)**:
given `r_basis : Fin f → TruncPoly F m` of valuation `N` whose `N`-th coefficients form a
`ZMod p`-basis of `F`, and `r_next : TruncPoly F m` of valuation `N + 1` with
`N + 1 < δ₀ * m`, proves unconditionally that `H[X + Y] - H[X]`, `H[X + Y * Z] - H[X]`,
`H[X + r_basis i * Z] - H[X]`, and `H[X + r_next * Z] - H[X]` CANNOT all be
`≤ c_gen * f * m * log p`. -/
theorem corollary1_5a_generator_escaped_ring_expansion
    {Ω : Type uΩ} {F : Type uF} {p m N : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fact p.Prime] [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m)
    {X Y Z : Ω → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    {η κ ε : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε_slack : ε * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 (Module.finrank (ZMod p) F) η κ / 20) * (m : ℝ))
    (hX_ent : H[X ; μ] ≤ (1 - η) * (Module.finrank (ZMod p) F : ℝ) * (m : ℝ) * log p)
    (hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)))
    (hN1_δ : ((N + 1 : ℕ) : ℝ) < entropicDelta0 (Module.finrank (ZMod p) F) η κ * (m : ℝ))
    (hN_lt : N < m) (hN1_lt : N + 1 < m)
    (r_basis : Fin (Module.finrank (ZMod p) F) → TruncPoly F m)
    (e : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F)
    (hrb_zero : ∀ i, ∀ j : Fin m, j.1 < N → (r_basis i).coeff j = 0)
    (hrb_lead : ∀ i, (r_basis i).coeff ⟨N, hN_lt⟩ = e i)
    (r_next : TruncPoly F m)
    (hrn_zero : ∀ j : Fin m, j.1 < N + 1 → r_next.coeff j = 0)
    (hrn_ne : r_next.coeff ⟨N + 1, hN1_lt⟩ ≠ 0) :
    let f := Module.finrank (ZMod p) F
    let Δ_gen := entropicC f (2 * (64 * (p : ℝ) ^ 3)) η κ * (f : ℝ) * (m : ℝ) * log p
    ¬ (H[X + Y ; μ] - H[X ; μ] ≤ Δ_gen ∧
       H[X + Y * Z ; μ] - H[X ; μ] ≤ Δ_gen ∧
       (∀ i : Fin f, H[X + (r_basis i * ·) ∘ Z ; μ] - H[X ; μ] ≤ Δ_gen) ∧
       H[X + (r_next * ·) ∘ Z ; μ] - H[X ; μ] ≤ Δ_gen) := by
  intro f Δ_gen ⟨hadd, hmul, hrb_ent, hrn_ent⟩
  set C_pfr : ℝ := 2 * (64 * (p : ℝ) ^ 3)
  set δ₀ : ℝ := entropicDelta0 f η κ
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have hC_pos : 0 < C_pfr := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity
  have hlogp_pos : 0 < log (p : ℝ) := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, hd_XU⟩ :=
    truncPoly_entropic_pfr_all_primes hX hY
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 1)) hYX.symm hadd
  obtain ⟨hΔ_nn, hε_H, hk₀_small, hH_upper, hH_proj⟩ :=
    pfr_submodule_to_step23_bounds hm hX hU_meas H hUnif hC_pos hη hκ hκ1
      hε_slack hX_ent hfrost le_rfl hd_XU
  obtain ⟨Bstar, hmass, _, hgood⟩ :=
    markov_half_mass_good_multipliers hX hY hZ hind hYX hmul
  set k₀ : ℕ := Nat.floor ((2 + 2 * C_pfr) * Δ_gen / log (p : ℝ))
  -- Adjoin 0, r_next, and {r_basis i} to Bstar!
  let B_ext : Finset (TruncPoly F m) :=
    insert 0 (insert r_next (Bstar ∪ Finset.univ.image r_basis))
  have hstab_of_ent : ∀ g : TruncPoly F m,
      H[X + (g * ·) ∘ Z ; μ] - H[X ; μ] ≤ 2 * Δ_gen →
      Module.finrank (ZMod p) (H ⊔ mulSub g H : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) H ≤ k₀ := by
    intro g hg
    have hindXZ : IndepFun X Z μ := hind.indepFun (by decide : (0 : Fin 3) ≠ 2)
    have hst := entropic_approx_stabilizer_finrank_bound H g hX hU_meas hUnif
      hindXZ (IdentDistrib.refl hX.aemeasurable) hZX
    have hle_real : ((Module.finrank (ZMod p)
        (H ⊔ mulSub (F := ZMod p) g H : Submodule (ZMod p) (TruncPoly F m)) -
          Module.finrank (ZMod p) H : ℕ) : ℝ) ≤ (2 + 2 * C_pfr) * Δ_gen / log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]
      linarith only [hst, hg, hd_XU]
    exact Nat.le_floor hle_real
  have hBext_stab : ∀ b ∈ B_ext,
      Module.finrank (ZMod p) (H ⊔ mulSub b H : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) H ≤ k₀ := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · have h0 : mulSub (F := ZMod p) (0 : TruncPoly F m) H = ⊥ := by
        ext x; simp [mulSub]
      rw [h0, sup_bot_eq, Nat.sub_self]
      exact Nat.zero_le _
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · exact hstab_of_ent b (by linarith only [hrn_ent, hΔ_nn])
      · rcases Finset.mem_union.mp hb2 with hbB | hbImg
        · exact hstab_of_ent b (hgood b hbB)
        · rcases Finset.mem_image.mp hbImg with ⟨i, _, rfl⟩
          exact hstab_of_ent (r_basis i) (by linarith only [hrb_ent i, hΔ_nn])
  have hBstar_sub : Bstar ⊆ B_ext := fun b hb =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
  have hBext_card : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) ≤
        ((B_ext.image (truncMap hk)).card : ℝ) := by
    intro k hk hk1
    have h1 := frostman_half_mass_proj_card_lower hk hX Bstar hmass (hfrost k hk hk1)
    have h2 : ((Bstar.image (truncMap hk)).card : ℝ) ≤
        ((B_ext.image (truncMap hk)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hBstar_sub)
    exact le_trans h1 h2
  -- Apply Step 2-3 core to B_ext to obtain an admissible twisted tree containing {0, r_next, r_basis i}.
  obtain ⟨d, E, γ, hd1, h2ef, _, htree⟩ :=
    entropic_ring_step23_core hm H B_ext hη hκ hκ1 (entropicDelta0_pos hf_pos hη)
      hε_H (le_of_eq (entropicDelta0_mul_uMinFactor hf_pos η κ))
      hε_slack hk₀_small hH_upper hH_proj hBext_stab hBext_card
  have hadm : isAdmissibleTreeParam d E :=
    (isAdmissibleTreeParam_iff_finrank_zmod p d E).mpr ⟨hd1, h2ef⟩
  have hN1_lt_L₀ : N + 1 < L₀ := by
    have hreal : ((N + 1 : ℕ) : ℝ) < (L₀ : ℝ) := lt_of_lt_of_le hN1_δ (Nat.le_ceil _)
    exact_mod_cast hreal
  have hN_lt_L₀ : N < L₀ := by omega
  have h0_mem : (0 : TruncPoly F m) ∈ B_ext := Finset.mem_insert_self 0 _
  have hrn_mem : r_next ∈ B_ext := Finset.mem_insert_of_mem (Finset.mem_insert_self r_next _)
  have hrb_mem : ∀ i : Fin f, r_basis i ∈ B_ext := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  -- r_next - 0 gives d ∣ N + 1.
  have hd_N1 : d ∣ N + 1 := by
    have h := htree r_next hrn_mem 0 h0_mem ⟨N + 1, hN1_lt⟩ hN1_lt_L₀
      (fun j hj => by simpa using hrn_zero j hj) (by simpa using hrn_ne)
    exact h.1
  -- r_basis i - 0 gives d ∣ N and (γ⁻¹)^(N/d) * e i ∈ E for all i : Fin f.
  have hrb_tree : ∀ i : Fin f, d ∣ N ∧ ((γ⁻¹ : Fˣ) : F) ^ (N / d) * e i ∈ E := by
    intro i
    have hei_ne : e i ≠ 0 := e.ne_zero i
    have h := htree (r_basis i) (hrb_mem i) 0 h0_mem ⟨N, hN_lt⟩ hN_lt_L₀
      (fun j hj => by simpa using hrb_zero i j hj) (by simpa [hrb_lead i] using hei_ne)
    simpa [hrb_lead i] using h
  have hd_N : d ∣ N := (hrb_tree ⟨0, hf_pos⟩).1
  have hd_eq1 : d = 1 := by
    have hd_sub : d ∣ (N + 1) - N := Nat.dvd_sub hd_N1 hd_N
    have : d ∣ 1 := by simpa using hd_sub
    exact Nat.dvd_one.mp this
  have hE_ne_top : E ≠ ⊤ := by
    rcases hadm with hd2 | ⟨_, hE⟩
    · omega
    · exact hE
  -- Since d = 1, (γ⁻¹)^N * e i ∈ E for all basis elements e i, forcing E = ⊤!
  apply hE_ne_top
  ext y
  simp only [Subfield.mem_top, iff_true]
  let u : Fˣ := (γ⁻¹) ^ N
  have hu_basis : ∀ i : Fin f, (u : F) * e i ∈ subfieldSubalgebra p E := by
    intro i
    have hi := (hrb_tree i).2
    rw [hd_eq1, Nat.div_one] at hi
    change (u : F) * e i ∈ E
    simpa [u, Units.val_pow_eq_pow_val] using hi
  have hrepr := e.sum_repr (((u⁻¹ : Fˣ) : F) * y)
  have hy_eq : y = ∑ i : Fin f, e.repr (((u⁻¹ : Fˣ) : F) * y) i • ((u : F) * e i) := by
    calc
      y = (u : F) * (((u⁻¹ : Fˣ) : F) * y) := by
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      _ = (u : F) * ∑ i : Fin f, e.repr (((u⁻¹ : Fˣ) : F) * y) i • e i := by rw [hrepr]
      _ = ∑ i : Fin f, (u : F) * (e.repr (((u⁻¹ : Fˣ) : F) * y) i • e i) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin f, e.repr (((u⁻¹ : Fˣ) : F) * y) i • ((u : F) * e i) :=
            Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _
  have hy_sub : y ∈ subfieldSubalgebra p E := by
    rw [hy_eq]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hu_basis i) _
  exact hy_sub

/-- **Corollary 1.5(a) Characteristic-2 Specialization** (`p = 2`, `C_PFR = 6`, `σ_2 = 1`,
unconditional via `truncPoly_entropic_pfr_char2`, ZERO twisted-tree hypothesis). -/
theorem corollary1_5a_generator_escaped_ring_expansion_char2
    {Ω : Type uΩ} {F : Type uF} {m N : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m)
    {X Y Z : Ω → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    {η κ ε : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε_slack : ε * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 (Module.finrank (ZMod 2) F) η κ / 20) * (m : ℝ))
    (hX_ent : H[X ; μ] ≤ (1 - η) * (Module.finrank (ZMod 2) F : ℝ) * (m : ℝ) * log 2)
    (hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)))
    (hN1_δ : ((N + 1 : ℕ) : ℝ) < entropicDelta0 (Module.finrank (ZMod 2) F) η κ * (m : ℝ))
    (hN_lt : N < m) (hN1_lt : N + 1 < m)
    (r_basis : Fin (Module.finrank (ZMod 2) F) → TruncPoly F m)
    (e : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F)
    (hrb_zero : ∀ i, ∀ j : Fin m, j.1 < N → (r_basis i).coeff j = 0)
    (hrb_lead : ∀ i, (r_basis i).coeff ⟨N, hN_lt⟩ = e i)
    (r_next : TruncPoly F m)
    (hrn_zero : ∀ j : Fin m, j.1 < N + 1 → r_next.coeff j = 0)
    (hrn_ne : r_next.coeff ⟨N + 1, hN1_lt⟩ ≠ 0) :
    let f := Module.finrank (ZMod 2) F
    let Δ_gen := entropicC f 6 η κ * (f : ℝ) * (m : ℝ) * log 2
    ¬ (H[X + Y ; μ] - H[X ; μ] ≤ Δ_gen ∧
       H[X + Y * Z ; μ] - H[X ; μ] ≤ Δ_gen ∧
       (∀ i : Fin f, H[X + (r_basis i * ·) ∘ Z ; μ] - H[X ; μ] ≤ Δ_gen) ∧
       H[X + (r_next * ·) ∘ Z ; μ] - H[X ; μ] ≤ Δ_gen) := by
  intro f Δ_gen ⟨hadd, hmul, hrb_ent, hrn_ent⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set C_pfr : ℝ := 6
  set δ₀ : ℝ := entropicDelta0 f η κ
  set L₀ : ℕ := Nat.ceil (δ₀ * (m : ℝ))
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have hC_pos : 0 < C_pfr := by norm_num
  have hlog2_pos : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, hd_XU⟩ :=
    truncPoly_entropic_pfr_char2 hX hY
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 1)) hYX.symm hadd
  obtain ⟨hΔ_nn, hε_H, hk₀_small, hH_upper, hH_proj⟩ :=
    pfr_submodule_to_step23_bounds (p := 2) hm hX hU_meas H hUnif hC_pos hη hκ hκ1
      hε_slack (by simpa using hX_ent) hfrost (by dsimp only [Δ_gen, C_pfr, f]; norm_num) hd_XU
  obtain ⟨Bstar, hmass, _, hgood⟩ :=
    markov_half_mass_good_multipliers hX hY hZ hind hYX hmul
  set k₀ : ℕ := Nat.floor ((2 + 2 * C_pfr) * Δ_gen / log (2 : ℝ))
  let B_ext : Finset (TruncPoly F m) :=
    insert 0 (insert r_next (Bstar ∪ Finset.univ.image r_basis))
  have hstab_of_ent : ∀ g : TruncPoly F m,
      H[X + (g * ·) ∘ Z ; μ] - H[X ; μ] ≤ 2 * Δ_gen →
      Module.finrank (ZMod 2) (H ⊔ mulSub g H : Submodule (ZMod 2) (TruncPoly F m)) -
        Module.finrank (ZMod 2) H ≤ k₀ := by
    intro g hg
    have hindXZ : IndepFun X Z μ := hind.indepFun (by decide : (0 : Fin 3) ≠ 2)
    have hst := entropic_approx_stabilizer_finrank_bound (p := 2) H g hX hU_meas hUnif
      hindXZ (IdentDistrib.refl hX.aemeasurable) hZX
    have hle_real : ((Module.finrank (ZMod 2)
        (H ⊔ mulSub (F := ZMod 2) g H : Submodule (ZMod 2) (TruncPoly F m)) -
          Module.finrank (ZMod 2) H : ℕ) : ℝ) ≤ (2 + 2 * C_pfr) * Δ_gen / log (2 : ℝ) := by
      rw [le_div_iff₀ hlog2_pos]
      have hst2 : ((Module.finrank (ZMod 2)
          (H ⊔ mulSub (F := ZMod 2) g H : Submodule (ZMod 2) (TruncPoly F m)) -
            Module.finrank (ZMod 2) H : ℕ) : ℝ) * log (2 : ℝ) ≤
          H[X + (g * ·) ∘ Z ; μ] - H[X ; μ] + 2 * d[X ; μ # U ; μU] := by
        simpa using hst
      linarith only [hst2, hg, hd_XU]
    exact Nat.le_floor hle_real
  have hBext_stab : ∀ b ∈ B_ext,
      Module.finrank (ZMod 2) (H ⊔ mulSub b H : Submodule (ZMod 2) (TruncPoly F m)) -
        Module.finrank (ZMod 2) H ≤ k₀ := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb1
    · have h0 : mulSub (F := ZMod 2) (0 : TruncPoly F m) H = ⊥ := by
        ext x; simp [mulSub]
      rw [h0, sup_bot_eq, Nat.sub_self]
      exact Nat.zero_le _
    · rcases Finset.mem_insert.mp hb1 with rfl | hb2
      · exact hstab_of_ent b (by linarith only [hrn_ent, hΔ_nn])
      · rcases Finset.mem_union.mp hb2 with hbB | hbImg
        · exact hstab_of_ent b (hgood b hbB)
        · rcases Finset.mem_image.mp hbImg with ⟨i, _, rfl⟩
          exact hstab_of_ent (r_basis i) (by linarith only [hrb_ent i, hΔ_nn])
  have hBstar_sub : Bstar ⊆ B_ext := fun b hb =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
  have hBext_card : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k →
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) ≤
        ((B_ext.image (truncMap hk)).card : ℝ) := by
    intro k hk hk1
    have h1 := frostman_half_mass_proj_card_lower hk hX Bstar hmass (hfrost k hk hk1)
    have h2 : ((Bstar.image (truncMap hk)).card : ℝ) ≤
        ((B_ext.image (truncMap hk)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hBstar_sub)
    exact le_trans h1 h2
  obtain ⟨d, E, γ, hd1, h2ef, _, htree⟩ :=
    entropic_ring_step23_core (p := 2) hm H B_ext hη hκ hκ1 (entropicDelta0_pos hf_pos hη)
      hε_H (le_of_eq (entropicDelta0_mul_uMinFactor hf_pos η κ))
      hε_slack (by simpa [k₀, C_pfr] using hk₀_small) hH_upper hH_proj hBext_stab hBext_card
  have hadm : isAdmissibleTreeParam d E :=
    (isAdmissibleTreeParam_iff_finrank_zmod 2 d E).mpr ⟨hd1, h2ef⟩
  have hN1_lt_L₀ : N + 1 < L₀ := by
    have hreal : ((N + 1 : ℕ) : ℝ) < (L₀ : ℝ) := lt_of_lt_of_le hN1_δ (Nat.le_ceil _)
    exact_mod_cast hreal
  have hN_lt_L₀ : N < L₀ := by omega
  have h0_mem : (0 : TruncPoly F m) ∈ B_ext := Finset.mem_insert_self 0 _
  have hrn_mem : r_next ∈ B_ext := Finset.mem_insert_of_mem (Finset.mem_insert_self r_next _)
  have hrb_mem : ∀ i : Fin f, r_basis i ∈ B_ext := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  have hd_N1 : d ∣ N + 1 := by
    have h := htree r_next hrn_mem 0 h0_mem ⟨N + 1, hN1_lt⟩ hN1_lt_L₀
      (fun j hj => by simpa using hrn_zero j hj) (by simpa using hrn_ne)
    exact h.1
  have hrb_tree : ∀ i : Fin f, d ∣ N ∧ ((γ⁻¹ : Fˣ) : F) ^ (N / d) * e i ∈ E := by
    intro i
    have hei_ne : e i ≠ 0 := e.ne_zero i
    have h := htree (r_basis i) (hrb_mem i) 0 h0_mem ⟨N, hN_lt⟩ hN_lt_L₀
      (fun j hj => by simpa using hrb_zero i j hj) (by simpa [hrb_lead i] using hei_ne)
    simpa [hrb_lead i] using h
  have hd_N : d ∣ N := (hrb_tree ⟨0, hf_pos⟩).1
  have hd_eq1 : d = 1 := by
    have hd_sub : d ∣ (N + 1) - N := Nat.dvd_sub hd_N1 hd_N
    have : d ∣ 1 := by simpa using hd_sub
    exact Nat.dvd_one.mp this
  have hE_ne_top : E ≠ ⊤ := by
    rcases hadm with hd2 | ⟨_, hE⟩
    · omega
    · exact hE
  apply hE_ne_top
  ext y
  simp only [Subfield.mem_top, iff_true]
  let u : Fˣ := (γ⁻¹) ^ N
  have hu_basis : ∀ i : Fin f, (u : F) * e i ∈ subfieldSubalgebra 2 E := by
    intro i
    have hi := (hrb_tree i).2
    rw [hd_eq1, Nat.div_one] at hi
    change (u : F) * e i ∈ E
    simpa [u, Units.val_pow_eq_pow_val] using hi
  have hrepr := e.sum_repr (((u⁻¹ : Fˣ) : F) * y)
  have hy_eq : y = ∑ i : Fin f, e.repr (((u⁻¹ : Fˣ) : F) * y) i • ((u : F) * e i) := by
    calc
      y = (u : F) * (((u⁻¹ : Fˣ) : F) * y) := by
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      _ = (u : F) * ∑ i : Fin f, e.repr (((u⁻¹ : Fˣ) : F) * y) i • e i := by rw [hrepr]
      _ = ∑ i : Fin f, (u : F) * (e.repr (((u⁻¹ : Fˣ) : F) * y) i • e i) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin f, e.repr (((u⁻¹ : Fˣ) : F) * y) i • ((u : F) * e i) :=
            Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _
  have hy_sub : y ∈ subfieldSubalgebra 2 E := by
    rw [hy_eq]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hu_basis i) _
  exact hy_sub

end Theorem14cGeneratorEscaped

/-! ### Section 5: Cantor Finsets & Theorem 1.4(c) Uniform Cantor Entropic Expansion -/

section UniformCantorExpansion

/-- The digit-restricted Cantor set `{x : TruncPoly F m | ∀ j, x.coeff j ∈ D}`. -/
def cantorFinset {F : Type*} [Fintype F] [DecidableEq F] (D : Finset F) (m : ℕ) :
    Finset (TruncPoly F m) :=
  Finset.univ.filter (fun x : TruncPoly F m => ∀ j : Fin m, x.coeff j ∈ D)

lemma mem_cantorFinset {F : Type*} [Fintype F] [DecidableEq F] {D : Finset F} {m : ℕ}
    {x : TruncPoly F m} :
    x ∈ cantorFinset D m ↔ ∀ j : Fin m, x.coeff j ∈ D := by
  simp [cantorFinset]

lemma card_cantorFinset {F : Type*} [Fintype F] [DecidableEq F] (D : Finset F) (m : ℕ) :
    (cantorFinset D m).card = D.card ^ m := by
  let e : {x : TruncPoly F m // x ∈ cantorFinset D m} ≃ (Fin m → {c : F // c ∈ D}) :=
    { toFun := fun x j => ⟨x.1.coeff j, (mem_cantorFinset.mp x.2) j⟩
      invFun := fun f =>
        ⟨⟨fun j => (f j).1⟩, mem_cantorFinset.mpr fun j => (f j).2⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext; ext j; rfl
      right_inv := fun f => by
        funext j; apply Subtype.ext; rfl }
  have h1 := Fintype.card_congr e
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h1

lemma card_filter_truncMap_cantorFinset_le {F : Type*} [Fintype F] [DecidableEq F]
    (D : Finset F) {m k : ℕ} (hk : k ≤ m) (a : TruncPoly F k) :
    ((cantorFinset D m).filter (fun x => truncMap hk x = a)).card ≤ D.card ^ (m - k) := by
  let φ : {x : TruncPoly F m // x ∈ (cantorFinset D m).filter (fun x => truncMap hk x = a)} →
      (Fin (m - k) → {c : F // c ∈ D}) :=
    fun x i => ⟨x.1.coeff ⟨k + i.1, by omega⟩,
      (mem_cantorFinset.mp (Finset.mem_filter.mp x.2).1) ⟨k + i.1, by omega⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    apply Subtype.ext
    ext j
    have ha₁ : truncMap hk x₁ = a := (Finset.mem_filter.mp hx₁).2
    have ha₂ : truncMap hk x₂ = a := (Finset.mem_filter.mp hx₂).2
    by_cases hjk : j.1 < k
    · have h1 : x₁.coeff j = a.coeff ⟨j.1, hjk⟩ := by
        rw [← ha₁]; rfl
      have h2 : x₂.coeff j = a.coeff ⟨j.1, hjk⟩ := by
        rw [← ha₂]; rfl
      exact h1.trans h2.symm
    · have hsub : j.1 - k < m - k := by omega
      have hval := congrArg (fun f => (f ⟨j.1 - k, hsub⟩).1) h
      have hidx : (⟨k + (j.1 - k), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simpa [φ, hidx] using hval
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
  exact hle

/-- Inductive fiber-branching cardinality bound on `S.image (truncMap hL)`. -/
lemma card_image_truncMap_le_prod_branching
    {F : Type*} [DecidableEq F] {m L : ℕ} (hL : L ≤ m)
    (S : Finset (TruncPoly F m)) (B : ℕ → ℕ)
    (hbranch : ∀ (j : ℕ) (hj : j < L) (y : TruncPoly F j),
      ((S.filter (fun x => truncMap (le_trans (Nat.le_of_lt hj) hL) x = y)).image
        (fun x => x.coeff ⟨j, lt_of_lt_of_le hj hL⟩)).card ≤ B j) :
    (S.image (truncMap hL)).card ≤ ∏ j : Fin L, B j.1 := by
  have hind : ∀ (k : ℕ) (hk : k ≤ L),
      (S.image (truncMap (le_trans hk hL))).card ≤ ∏ j : Fin k, B j.1 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      exact Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    | succ k ih =>
      intro hk1
      have hk : k ≤ L := le_trans (Nat.le_succ k) hk1
      have hcomp : (S.image (truncMap (le_trans hk1 hL))).image (truncMap (Nat.le_succ k)) =
          S.image (truncMap (le_trans hk hL)) := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by ext j; rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨truncMap (le_trans hk1 hL) x, ⟨x, hx, rfl⟩, by ext j; rfl⟩
      rw [Finset.card_eq_sum_card_image (truncMap (Nat.le_succ k)), hcomp]
      have hfib_le : ∀ y ∈ S.image (truncMap (le_trans hk hL)),
          ((S.image (truncMap (le_trans hk1 hL))).filter
            (fun z => truncMap (Nat.le_succ k) z = y)).card ≤ B k := by
        intro y _
        let Fz := (S.image (truncMap (le_trans hk1 hL))).filter
          (fun z => truncMap (Nat.le_succ k) z = y)
        let evalk : TruncPoly F (k + 1) → F := fun z => z.coeff ⟨k, Nat.lt_succ_self k⟩
        have hinj : Set.InjOn evalk (Fz : Set (TruncPoly F (k + 1))) := by
          intro z₁ hz₁ z₂ hz₂ heq
          have hy₁ : truncMap (Nat.le_succ k) z₁ = y := (Finset.mem_filter.mp hz₁).2
          have hy₂ : truncMap (Nat.le_succ k) z₂ = y := (Finset.mem_filter.mp hz₂).2
          ext j
          by_cases hjk : j.1 < k
          · have h1 : z₁.coeff j = y.coeff ⟨j.1, hjk⟩ := by rw [← hy₁]; rfl
            have h2 : z₂.coeff j = y.coeff ⟨j.1, hjk⟩ := by rw [← hy₂]; rfl
            exact h1.trans h2.symm
          · have hj_lt : j.1 < k + 1 := j.2
            have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
            rw [hjeq]
            exact heq
        have hsub : Fz.image evalk ⊆
            (S.filter (fun x => truncMap (le_trans hk hL) x = y)).image
              (fun x => x.coeff ⟨k, lt_of_lt_of_le (Nat.lt_of_succ_le hk1) hL⟩) := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
          rcases Finset.mem_filter.mp hz with ⟨hz_img, hzy⟩
          rcases Finset.mem_image.mp hz_img with ⟨x, hx, rfl⟩
          refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
          rw [← hzy]; ext j; rfl
        calc
          Fz.card = (Fz.image evalk).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((S.filter (fun x => truncMap (le_trans hk hL) x = y)).image
                (fun x => x.coeff ⟨k, lt_of_lt_of_le (Nat.lt_of_succ_le hk1) hL⟩)).card :=
                Finset.card_le_card hsub
          _ ≤ B k := hbranch k (Nat.lt_of_succ_le hk1) y
      calc
        ∑ y ∈ S.image (truncMap (le_trans hk hL)),
            ((S.image (truncMap (le_trans hk1 hL))).filter
              (fun z => truncMap (Nat.le_succ k) z = y)).card
            ≤ ∑ _y ∈ S.image (truncMap (le_trans hk hL)), B k := Finset.sum_le_sum hfib_le
        _ = (S.image (truncMap (le_trans hk hL))).card * B k := by
              simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (∏ j : Fin k, B j.1) * B k := Nat.mul_le_mul_right (B k) (ih hk)
        _ = ∏ j : Fin (k + 1), B j.1 := by rw [Fin.prod_univ_castSucc]; rfl
  exact hind L le_rfl

private lemma bernoulli_one_sub_pow_le {β : ℝ} (hβ1 : β ≤ 1) (n : ℕ) :
    (1 - β) ^ n * (1 + (n : ℝ) * β) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_nn : 0 ≤ (1 - β) ^ n := pow_nonneg (by linarith only [hβ1]) n
    have hstep : (1 - β) * (1 + ((n + 1 : ℕ) : ℝ) * β) ≤ 1 + (n : ℝ) * β := by
      push_cast
      nlinarith only [sq_nonneg β]
    calc
      (1 - β) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * β)
          = (1 - β) ^ n * ((1 - β) * (1 + ((n + 1 : ℕ) : ℝ) * β)) := by ring
      _ ≤ (1 - β) ^ n * (1 + (n : ℝ) * β) := mul_le_mul_of_nonneg_left hstep hpow_nn
      _ ≤ 1 := ih

/-- **Cantor Uniform Twisted-Tree Mass Upper Bound (`cantor_uniform_twisted_tree_mass_lt_half`)**:
for ANY admissible `(d, E)` (`2 ≤ d ∨ (d = 1 ∧ E ≠ ⊤)`), `γ : Fˣ`, digit set `D : Finset F`
with `2 ≤ D.card` not contained in any proper affine `E`-line `a + u E`, and depth
`max 4 (D.card + 1) ≤ L ≤ m`, if `isTwistedValuationTree d E γ L B`, then
`((B ∩ cantorFinset D m).image (truncMap hL)).card / |D|^L < 1 / 2`. -/
theorem cantor_uniform_twisted_tree_mass_lt_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m L d : ℕ}
    (hL : L ≤ m) (E : Subfield F) (γ : Fˣ)
    (D : Finset F) (hD2 : 2 ≤ D.card)
    (hD_nonaff : ∀ (E' : Subfield F), E' ≠ ⊤ → ∀ (a : F) (u : Fˣ),
      ¬ (∀ c ∈ D, ((u⁻¹ : Fˣ) : F) * (c - a) ∈ E'))
    (hL_ge : max 4 (D.card + 1) ≤ L)
    (hadm : isAdmissibleTreeParam d E)
    (B : Finset (TruncPoly F m)) (hT : isTwistedValuationTree d E γ L B) :
    (((B ∩ cantorFinset D m).image (truncMap hL)).card : ℝ) / ((D.card : ℝ) ^ L) < 1 / 2 := by
  set S : Finset (TruncPoly F m) := B ∩ cantorFinset D m
  have hTS : isTwistedValuationTree d E γ L S :=
    isTwistedValuationTree_mono Finset.inter_subset_left hT
  have hS_cantor : ∀ x ∈ S, ∀ j : Fin m, x.coeff j ∈ D := fun x hx =>
    mem_cantorFinset.mp (Finset.mem_inter.mp hx).2
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pow_pos : (0 : ℝ) < (D.card : ℝ) ^ L := pow_pos hD_pos L
  rw [div_lt_iff₀ hD_pow_pos]
  rcases hadm with hd2 | ⟨rfl, hE_ne⟩
  · -- Case 1: d ≥ 2. Branching ≤ |D| when d ∣ j, and ≤ 1 otherwise.
    have hcard := card_image_truncMap_le_prod_branching hL S
      (fun j => if d ∣ j then D.card else 1) (by
        intro j hj y
        set Fy := S.filter (fun x => truncMap (le_trans (Nat.le_of_lt hj) hL) x = y)
        split_ifs with hdj
        · refine Finset.card_le_card fun c hc => ?_
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          exact hS_cantor x (Finset.mem_filter.mp hx).1 _
        · by_cases hne : Fy.Nonempty
          · obtain ⟨x₀, hx₀⟩ := hne
            have hsub : Fy.image (fun x => x.coeff ⟨j, lt_of_lt_of_le hj hL⟩) ⊆
                {x₀.coeff ⟨j, lt_of_lt_of_le hj hL⟩} := by
              intro c hc
              rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
              rw [Finset.mem_singleton]
              by_contra hne_c
              have hzero : ∀ i : Fin m, i.1 < j → (x - x₀).coeff i = 0 := by
                intro i hi
                have hx_y := (Finset.mem_filter.mp hx).2
                have hx₀_y := (Finset.mem_filter.mp hx₀).2
                have h1 : x.coeff i = y.coeff ⟨i.1, hi⟩ := by rw [← hx_y]; rfl
                have h2 : x₀.coeff i = y.coeff ⟨i.1, hi⟩ := by rw [← hx₀_y]; rfl
                rw [TruncPoly.sub_coeff, h1, h2, sub_self]
              have hne_sub : (x - x₀).coeff ⟨j, lt_of_lt_of_le hj hL⟩ ≠ 0 := by
                rw [TruncPoly.sub_coeff]
                exact sub_ne_zero.mpr hne_c
              exact hdj (hTS x (Finset.mem_filter.mp hx).1 x₀ (Finset.mem_filter.mp hx₀).1
                ⟨j, lt_of_lt_of_le hj hL⟩ hj hzero hne_sub).1
            exact (Finset.card_le_card hsub).trans (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty, Finset.card_empty]
            exact Nat.zero_le 1)
    have hprod_eq : (∏ j : Fin L, (if d ∣ j.1 then D.card else 1)) =
        D.card ^ ((L + d - 1) / d) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        card_filter_dvd_fin (by omega : 1 ≤ d) L]
    rw [hprod_eq] at hcard
    have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL_ge
    have hdiv_le : (L + d - 1) / d ≤ L - 2 := by
      have hlt : L + d - 1 < (L - 1) * d := by
        have h1 : (L - 2) * 2 ≤ (L - 2) * d := Nat.mul_le_mul_left (L - 2) hd2
        have h2 : (L - 1) * d = (L - 2) * d + d := by
          have : L - 1 = (L - 2) + 1 := by omega
          rw [this, Nat.add_mul, one_mul]
        omega
      have hdiv_lt : (L + d - 1) / d < L - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    have hcard_le2 : (S.image (truncMap hL)).card ≤ D.card ^ (L - 2) :=
      le_trans hcard (Nat.pow_le_pow_right (by omega) hdiv_le)
    have hcard_real : ((S.image (truncMap hL)).card : ℝ) ≤ (D.card : ℝ) ^ (L - 2) := by
      exact_mod_cast hcard_le2
    have hsplit : (D.card : ℝ) ^ L = (D.card : ℝ) ^ (L - 2) * (D.card : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hDsq : (4 : ℝ) ≤ (D.card : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD2
      nlinarith only [h2]
    have hpow_pos : (0 : ℝ) < (D.card : ℝ) ^ (L - 2) := pow_pos hD_pos (L - 2)
    rw [hsplit]
    nlinarith only [hcard_real, hDsq, hpow_pos]
  · -- Case 2: d = 1 and E ≠ ⊤. Branching ≤ |D| - 1 at every coordinate j < L.
    have hcard := card_image_truncMap_le_prod_branching hL S (fun _ => D.card - 1) (by
      intro j hj y
      set Fy := S.filter (fun x => truncMap (le_trans (Nat.le_of_lt hj) hL) x = y)
      by_cases hne : Fy.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        set a : F := x₀.coeff ⟨j, lt_of_lt_of_le hj hL⟩
        set u : Fˣ := γ ^ j
        have hnot := hD_nonaff E hE_ne a u
        push Not at hnot
        obtain ⟨cstar, hcstar_D, hcstar_notE⟩ := hnot
        have hsub : Fy.image (fun x => x.coeff ⟨j, lt_of_lt_of_le hj hL⟩) ⊆ D.erase cstar := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, hS_cantor x (Finset.mem_filter.mp hx).1 _⟩
          intro hceq
          by_cases hca : cstar = a
          · apply hcstar_notE
            rw [hca, sub_self, mul_zero]
            exact E.zero_mem
          · have hzero : ∀ i : Fin m, i.1 < j → (x - x₀).coeff i = 0 := by
              intro i hi
              have hx_y := (Finset.mem_filter.mp hx).2
              have hx₀_y := (Finset.mem_filter.mp hx₀).2
              have h1 : x.coeff i = y.coeff ⟨i.1, hi⟩ := by rw [← hx_y]; rfl
              have h2 : x₀.coeff i = y.coeff ⟨i.1, hi⟩ := by rw [← hx₀_y]; rfl
              rw [TruncPoly.sub_coeff, h1, h2, sub_self]
            have hne_sub : (x - x₀).coeff ⟨j, lt_of_lt_of_le hj hL⟩ ≠ 0 := by
              rw [TruncPoly.sub_coeff, hceq]
              exact sub_ne_zero.mpr hca
            have hmemE := (hTS x (Finset.mem_filter.mp hx).1 x₀ (Finset.mem_filter.mp hx₀).1
              ⟨j, lt_of_lt_of_le hj hL⟩ hj hzero hne_sub).2
            rw [Nat.div_one, TruncPoly.sub_coeff, hceq] at hmemE
            have hu_inv : ((u⁻¹ : Fˣ) : F) = ((γ⁻¹ : Fˣ) : F) ^ j := by
              simp [u, Units.val_pow_eq_pow_val, inv_pow]
            rw [← hu_inv] at hmemE
            exact hcstar_notE hmemE
        calc
          (Fy.image (fun x => x.coeff ⟨j, lt_of_lt_of_le hj hL⟩)).card
              ≤ (D.erase cstar).card := Finset.card_le_card hsub
          _ = D.card - 1 := Finset.card_erase_of_mem hcstar_D
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty, Finset.card_empty]
        exact Nat.zero_le _)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
    have hcard_real : ((S.image (truncMap hL)).card : ℝ) ≤ ((D.card - 1 : ℕ) : ℝ) ^ L := by
      exact_mod_cast hcard
    have hsub_eq : ((D.card - 1 : ℕ) : ℝ) = (D.card : ℝ) * (1 - 1 / (D.card : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ D.card), Nat.cast_one]
      field_simp [hD_pos.ne']
    have hL_D1 : D.card + 1 ≤ L := le_trans (le_max_right _ _) hL_ge
    have hbern := bernoulli_one_sub_pow_le (β := 1 / (D.card : ℝ)) (by
      rw [div_le_iff₀ hD_pos, one_mul]; exact_mod_cast (by omega : 1 ≤ D.card)) L
    have h2lt : (2 : ℝ) < 1 + (L : ℝ) * (1 / (D.card : ℝ)) := by
      have h1 : (D.card : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL_D1
      have h2 : (1 : ℝ) < (L : ℝ) / (D.card : ℝ) := by
        rw [one_lt_div hD_pos]; linarith only [h1]
      linarith only [h2, mul_one_div (L : ℝ) (D.card : ℝ)]
    have hpow_lt : (1 - 1 / (D.card : ℝ)) ^ L < 1 / 2 := by
      have hnn : 0 ≤ (1 - 1 / (D.card : ℝ)) ^ L := pow_nonneg (by
        have h1 : 1 / (D.card : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hD_pos, one_mul]; exact_mod_cast (by omega : 1 ≤ D.card)
        linarith only [h1]) L
      nlinarith only [hbern, h2lt, hnn]
    rw [hsub_eq, mul_pow] at hcard_real
    have hstrict : (D.card : ℝ) ^ L * (1 - 1 / (D.card : ℝ)) ^ L < (1 / 2 : ℝ) * (D.card : ℝ) ^ L := by
      nlinarith only [hpow_lt, hD_pow_pos]
    linarith only [hcard_real, hstrict]

/-- Uniform distribution on a finite set assigns equal mass `1 / |S|` to every element of `S`
and mass `|B ∩ S| / |S|` to any `B : Finset α`. -/
lemma isUniform_measureReal_finset {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {S : Finset α} {X : Ω → α} (hX : Measurable X) (hUnif : IsUniform (S : Set α) X μ)
    (B : Finset α) :
    (μ.map X).real (B : Set α) = ((B ∩ S).card : ℝ) / (S.card : ℝ) := by
  have hprobX : IsProbabilityMeasure (μ.map X) := ⟨by simp [Measure.map_apply hX .univ]⟩
  have hsum_fin : ∀ T : Finset α, (μ.map X).real (T : Set α) = ∑ a ∈ T, (μ.map X).real {a} := by
    intro T
    have hbi : (T : Set α) = ⋃ a ∈ T, ({a} : Set α) := by ext x; simp
    have hdisj : Set.PairwiseDisjoint (T : Set α) (fun a : α => ({a} : Set α)) := by
      intro a₁ _ a₂ _ hne; exact Set.disjoint_singleton.mpr hne
    rw [hbi, measureReal_def, measure_biUnion_finset hdisj (fun a _ => .singleton a),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  have hzero_out : ∀ a : α, a ∉ S → (μ.map X).real {a} = 0 := by
    intro a ha
    rw [map_measureReal_apply hX (.singleton a), measureReal_def]
    have hsub : X ⁻¹' {a} ⊆ X ⁻¹' (S : Set α)ᶜ := fun ω hω => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Finset.mem_coe] at hω ⊢
      exact hω ▸ ha
    rw [measure_mono_null hsub hUnif.measure_preimage_compl, ENNReal.toReal_zero]
  by_cases hSne : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hSne
    have heq_in : ∀ a ∈ S, (μ.map X).real {a} = (μ.map X).real {s₀} := by
      intro a ha
      rw [map_measureReal_apply hX (.singleton a), map_measureReal_apply hX (.singleton s₀),
        measureReal_def, measureReal_def, hUnif.eq_of_mem ha hs₀]
    have hsum_S : (μ.map X).real (S : Set α) = 1 := by
      rw [map_measureReal_apply hX .of_discrete]
      have hcompl : μ (X ⁻¹' (S : Set α)ᶜ) = 0 := hUnif.measure_preimage_compl
      have hunion : X ⁻¹' (S : Set α) ∪ X ⁻¹' (S : Set α)ᶜ = Set.univ := by ext ω; simp
      have hdisj : Disjoint (X ⁻¹' (S : Set α)) (X ⁻¹' (S : Set α)ᶜ) :=
        Set.disjoint_left.mpr fun ω h1 h2 => h2 h1
      have hmeas_one : μ (X ⁻¹' (S : Set α)) = 1 := by
        have h := measure_union (μ := μ) hdisj (hX .of_discrete)
        rw [hunion, measure_univ, hcompl, add_zero] at h
        exact h.symm
      rw [measureReal_def, hmeas_one, ENNReal.toReal_one]
    have hpt : (μ.map X).real {s₀} = 1 / (S.card : ℝ) := by
      have h1 : (S.card : ℝ) * (μ.map X).real {s₀} = 1 := by
        calc
          (S.card : ℝ) * (μ.map X).real {s₀}
              = ∑ _a ∈ S, (μ.map X).real {s₀} := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ a ∈ S, (μ.map X).real {a} := Finset.sum_congr rfl fun a ha => (heq_in a ha).symm
          _ = (μ.map X).real (S : Set α) := (hsum_fin S).symm
          _ = 1 := hsum_S
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀⟩)
      exact eq_one_div_of_mul_eq_one_right h1
    rw [hsum_fin B]
    have hsplit : ∑ a ∈ B, (μ.map X).real {a} = ∑ a ∈ B ∩ S, (μ.map X).real {a} := by
      refine (Finset.sum_subset Finset.inter_subset_left fun a haB haNot => ?_).symm
      apply hzero_out a
      intro haS
      exact haNot (Finset.mem_inter.mpr ⟨haB, haS⟩)
    rw [hsplit]
    calc
      ∑ a ∈ B ∩ S, (μ.map X).real {a}
          = ∑ _a ∈ B ∩ S, (1 / (S.card : ℝ)) :=
            Finset.sum_congr rfl fun a ha => (heq_in a (Finset.mem_inter.mp ha).2).trans hpt
      _ = ((B ∩ S).card : ℝ) * (1 / (S.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((B ∩ S).card : ℝ) / (S.card : ℝ) := by ring
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hSe
    rw [hsum_fin B, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact Finset.sum_eq_zero fun a _ => hzero_out a (Finset.notMem_empty a)

/-- **Theorem 1.4(c) (Uniform Cantor Entropic Expansion)**:
for `X, Y, Z` i.i.d. uniform on `cantorFinset D m` where `2 ≤ |D| < |F|` and `D` is not
contained in any proper affine `E`-line `a + u E`, with `κ = log |D| / log |F|` and `η = 1 - κ`,
for all sufficiently large `m`,
`c_ent * f * m * log p < max (H[X + Y ; μ] - H[X ; μ]) (H[X + Y * Z ; μ] - H[X ; μ])`. -/
theorem corollary1_5b_uniform_cantor_entropic_expansion
    {Ω : Type uΩ} {F : Type uF} {p m : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fact p.Prime] [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m) (D : Finset F) (hD2 : 2 ≤ D.card) (hD_lt : D.card < Fintype.card F)
    (hD_nonaff : ∀ (E : Subfield F), E ≠ ⊤ → ∀ (a : F) (u : Fˣ),
      ¬ (∀ c ∈ D, ((u⁻¹ : Fˣ) : F) * (c - a) ∈ E))
    {X Y Z : Ω → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    (hUnif : IsUniform (cantorFinset D m : Set (TruncPoly F m)) X μ)
    (hm_slack : (2 : ℝ) ≤
      ((log (D.card : ℝ) / log (Fintype.card F : ℝ)) ^ 2 *
        entropicDelta0 (Module.finrank (ZMod p) F)
          (1 - log (D.card : ℝ) / log (Fintype.card F : ℝ))
          (log (D.card : ℝ) / log (Fintype.card F : ℝ)) / 20) * (m : ℝ))
    (hm_cantor : (max 4 (D.card + 1) : ℝ) ≤
      entropicDelta0 (Module.finrank (ZMod p) F)
        (1 - log (D.card : ℝ) / log (Fintype.card F : ℝ))
        (log (D.card : ℝ) / log (Fintype.card F : ℝ)) * (m : ℝ)) :
    let f := Module.finrank (ZMod p) F
    let κ := log (D.card : ℝ) / log (Fintype.card F : ℝ)
    let η := 1 - κ
    let c_ent := entropicC f (2 * (64 * (p : ℝ) ^ 3)) η κ
    c_ent * (f : ℝ) * (m : ℝ) * log p <
      max (H[X + Y ; μ] - H[X ; μ]) (H[X + Y * Z ; μ] - H[X ; μ]) := by
  intro f κ η c_ent
  by_contra hle
  push Not at hle
  have hadd : H[X + Y ; μ] - H[X ; μ] ≤ c_ent * (f : ℝ) * (m : ℝ) * log p :=
    le_trans (le_max_left _ _) hle
  have hmul : H[X + Y * Z ; μ] - H[X ; μ] ≤ c_ent * (f : ℝ) * (m : ℝ) * log p :=
    le_trans (le_max_right _ _) hle
  have hD_gt1 : (1 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 1 < D.card)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_trans zero_lt_one hD_gt1
  have hq_gtD : (D.card : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hD_lt
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := lt_trans hD_gt1 hq_gtD
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_trans zero_lt_one hq_gt1
  have hlogD_pos : 0 < log (D.card : ℝ) := Real.log_pos hD_gt1
  have hlogq_pos : 0 < log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hlogD_lt : log (D.card : ℝ) < log (Fintype.card F : ℝ) :=
    Real.log_lt_log hD_pos hq_gtD
  have hκ_pos : 0 < κ := div_pos hlogD_pos hlogq_pos
  have hκ_lt1 : κ < 1 := (div_lt_one hlogq_pos).mpr hlogD_lt
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hκ_lt1]
  have hlogF : log (Fintype.card F : ℝ) = (f : ℝ) * log (p : ℝ) := by
    rw [card_field_eq_pow_finrank p, Nat.cast_pow, Real.log_pow]
  -- 1. Compute H[X ; μ] = (1 - η) * f * m * log p.
  have hX_ent : H[X ; μ] ≤ (1 - η) * (f : ℝ) * (m : ℝ) * log (p : ℝ) := by
    rw [hUnif.entropy_eq' (Set.toFinite _) hX, Set.ncard_coe_finset, card_cantorFinset,
      Nat.cast_pow, Real.log_pow]
    have h1 : (1 - η) * (f : ℝ) * (m : ℝ) * log (p : ℝ) = (m : ℝ) * log (D.card : ℝ) := by
      have hκ_mul : κ * ((f : ℝ) * log (p : ℝ)) = log (D.card : ℝ) := by
        dsimp only [κ]
        rw [← hlogF, div_mul_cancel₀ _ hlogq_pos.ne']
      have h1η : 1 - η = κ := by dsimp only [η]; ring
      rw [h1η]
      calc
        κ * (f : ℝ) * (m : ℝ) * log (p : ℝ) = (m : ℝ) * (κ * ((f : ℝ) * log (p : ℝ))) := by ring
        _ = (m : ℝ) * log (D.card : ℝ) := by rw [hκ_mul]
    linarith only [h1]
  -- 2. Verify Frostman max-ball bound with ε = 0 at all scales 1 ≤ k ≤ m.
  have hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + 0 * (m : ℝ)) := by
    intro k hk _ a
    let Fib : Finset (TruncPoly F m) := Finset.univ.filter (fun x => truncMap hk x = a)
    have hpre : (μ.map (truncMap hk ∘ X)).real {a} = (μ.map X).real (Fib : Set (TruncPoly F m)) := by
      rw [map_measureReal_apply (.comp .of_discrete hX) (.singleton a),
        map_measureReal_apply hX .of_discrete]
      congr 1
      ext ω
      simp [Fib]
    rw [hpre, isUniform_measureReal_finset hX hUnif Fib, card_cantorFinset]
    have hinter_eq : Fib ∩ cantorFinset D m =
        (cantorFinset D m).filter (fun x => truncMap hk x = a) := by
      ext x; simp [Fib, and_comm]
    rw [hinter_eq]
    have hcard_le : (((cantorFinset D m).filter (fun x => truncMap hk x = a)).card : ℝ) ≤
        (D.card : ℝ) ^ (m - k) := by
      exact_mod_cast card_filter_truncMap_cantorFinset_le D hk a
    have hdiv_le : (((cantorFinset D m).filter (fun x => truncMap hk x = a)).card : ℝ) /
        ((D.card ^ m : ℕ) : ℝ) ≤ (D.card : ℝ) ^ (-(k : ℝ)) := by
      rw [Nat.cast_pow]
      have hsplit : (D.card : ℝ) ^ m = (D.card : ℝ) ^ (m - k) * (D.card : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hsplit, Real.rpow_neg hD_pos.le, Real.rpow_natCast, div_le_iff₀ (mul_pos (pow_pos hD_pos _) (pow_pos hD_pos _))]
      calc
        (((cantorFinset D m).filter (fun x => truncMap hk x = a)).card : ℝ)
            ≤ (D.card : ℝ) ^ (m - k) := hcard_le
        _ = ((D.card : ℝ) ^ k)⁻¹ * ((D.card : ℝ) ^ (m - k) * (D.card : ℝ) ^ k) := by
              field_simp [(pow_pos hD_pos k).ne']
    have hq_eq_D : (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + 0 * (m : ℝ)) =
        (D.card : ℝ) ^ (-(k : ℝ)) := by
      rw [zero_mul, add_zero, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hD_pos]
      congr 1
      dsimp only [κ]
      have : log (Fintype.card F : ℝ) * -(log (D.card : ℝ) / log (Fintype.card F : ℝ) * (k : ℝ)) =
          log (D.card : ℝ) * -(k : ℝ) := by
        field_simp [hlogq_pos.ne']
      exact this
    rw [hq_eq_D]
    exact hdiv_le
  -- 3. Invoke Theorem 1.4(b) at ε = 0.
  have hε_slack0 : (0 : ℝ) * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 f η κ / 20) * (m : ℝ) := by
    simpa only [zero_mul, zero_add] using hm_slack
  obtain ⟨Bstar, d, E, γ, hmass, _, hd1, h2ef, _, htree⟩ :=
    theorem1_4b_entropic_approx_subring_classification hm hX hY hZ hind hYX hZX
      hη_pos hκ_pos hκ_lt1.le hε_slack0 hX_ent hfrost hadd hmul
  -- 4. Compare mass ≥ 1/2 with cantor_uniform_twisted_tree_mass_lt_half!
  set L₀ : ℕ := Nat.ceil (entropicDelta0 f η κ * (m : ℝ))
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have hL₀_le_m : L₀ ≤ m := by
    refine Nat.ceil_le.mpr ?_
    have h1 := entropicDelta0_mul_uMinFactor hf_pos η κ
    have h2 : min (η / 8) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h3 : (1 : ℝ) ≤ (uMinFactor f κ : ℝ) := by exact_mod_cast uMinFactor_pos hf_pos κ
    have h4 : 0 < entropicDelta0 f η κ := entropicDelta0_pos hf_pos hη_pos
    have hδ_le1 : entropicDelta0 f η κ ≤ 1 := by nlinarith only [h1, h2, h3, h4]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hδ_le1, hm_nn]
  have hL₀_ge : max 4 (D.card + 1) ≤ L₀ := by
    have hreal : ((max 4 (D.card + 1) : ℕ) : ℝ) ≤ (L₀ : ℝ) := by
      have h1 : ((max 4 (D.card + 1) : ℕ) : ℝ) = max (4 : ℝ) ((D.card : ℝ) + 1) := by
        push_cast; rfl
      rw [h1]
      exact le_trans hm_cantor (Nat.le_ceil _)
    exact_mod_cast hreal
  have hadm : isAdmissibleTreeParam d E :=
    (isAdmissibleTreeParam_iff_finrank_zmod p d E).mpr ⟨hd1, h2ef⟩
  have hlt := cantor_uniform_twisted_tree_mass_lt_half hL₀_le_m E γ D hD2 hD_nonaff hL₀_ge hadm
    Bstar htree
  -- Bound 1/2 ≤ |Bstar ∩ cantorFinset D m| / |D|^m ≤ |π_{L₀}(Bstar ∩ cantorFinset D m)| / |D|^{L₀}.
  rw [isUniform_measureReal_finset hX hUnif Bstar, card_cantorFinset, Nat.cast_pow] at hmass
  have hcard_fib : (Bstar ∩ cantorFinset D m).card ≤
      ((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card * D.card ^ (m - L₀) := by
    rw [Finset.card_eq_sum_card_image (truncMap hL₀_le_m)]
    calc
      ∑ y ∈ (Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m),
          ((Bstar ∩ cantorFinset D m).filter (fun x => truncMap hL₀_le_m x = y)).card
          ≤ ∑ _y ∈ (Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m), D.card ^ (m - L₀) := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact le_trans
              (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right))
              (card_filter_truncMap_cantorFinset_le D hL₀_le_m y)
      _ = ((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card * D.card ^ (m - L₀) := by
            simp [Finset.sum_const, smul_eq_mul]
  have hmass_proj : (1 : ℝ) / 2 ≤
      (((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card : ℝ) / ((D.card : ℝ) ^ L₀) := by
    have hreal : ((Bstar ∩ cantorFinset D m).card : ℝ) ≤
        (((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card : ℝ) *
          (D.card : ℝ) ^ (m - L₀) := by
      exact_mod_cast hcard_fib
    have hsplit : (D.card : ℝ) ^ m = (D.card : ℝ) ^ L₀ * (D.card : ℝ) ^ (m - L₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hL₀_le_m]
    have hpow_m_pos : (0 : ℝ) < (D.card : ℝ) ^ m := pow_pos hD_pos m
    have hpow_L_pos : (0 : ℝ) < (D.card : ℝ) ^ L₀ := pow_pos hD_pos L₀
    have hpow_sub_pos : (0 : ℝ) < (D.card : ℝ) ^ (m - L₀) := pow_pos hD_pos (m - L₀)
    have h1 : ((Bstar ∩ cantorFinset D m).card : ℝ) / (D.card : ℝ) ^ m ≤
        (((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card : ℝ) / (D.card : ℝ) ^ L₀ := by
      rw [div_le_div_iff₀ hpow_m_pos hpow_L_pos, hsplit]
      nlinarith only [hreal, hpow_L_pos]
    linarith only [hmass, h1]
  linarith only [hmass_proj, hlt]

/-- **Corollary 1.5(b) Characteristic-2 Specialization** (`p = 2`, `C_PFR = 6`, `σ_2 = 1`,
unconditional uniform Cantor entropic expansion via `theorem1_4b_entropic_approx_subring_classification_char2`). -/
theorem corollary1_5b_uniform_cantor_entropic_expansion_char2
    {Ω : Type uΩ} {F : Type uF} {m : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    [∀ k : ℕ, MeasurableSpace (TruncPoly F k)] [∀ k : ℕ, MeasurableSingletonClass (TruncPoly F k)]
    (hm : 0 < m) (D : Finset F) (hD2 : 2 ≤ D.card) (hD_lt : D.card < Fintype.card F)
    (hD_nonaff : ∀ (E : Subfield F), E ≠ ⊤ → ∀ (a : F) (u : Fˣ),
      ¬ (∀ c ∈ D, ((u⁻¹ : Fˣ) : F) * (c - a) ∈ E))
    {X Y Z : Ω → TruncPoly F m}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ)
    (hYX : IdentDistrib Y X μ μ) (hZX : IdentDistrib Z X μ μ)
    (hUnif : IsUniform (cantorFinset D m : Set (TruncPoly F m)) X μ)
    (hm_slack : (2 : ℝ) ≤
      ((log (D.card : ℝ) / log (Fintype.card F : ℝ)) ^ 2 *
        entropicDelta0 (Module.finrank (ZMod 2) F)
          (1 - log (D.card : ℝ) / log (Fintype.card F : ℝ))
          (log (D.card : ℝ) / log (Fintype.card F : ℝ)) / 20) * (m : ℝ))
    (hm_cantor : (max 4 (D.card + 1) : ℝ) ≤
      entropicDelta0 (Module.finrank (ZMod 2) F)
        (1 - log (D.card : ℝ) / log (Fintype.card F : ℝ))
        (log (D.card : ℝ) / log (Fintype.card F : ℝ)) * (m : ℝ)) :
    let f := Module.finrank (ZMod 2) F
    let κ := log (D.card : ℝ) / log (Fintype.card F : ℝ)
    let η := 1 - κ
    let c_ent := entropicC f 6 η κ
    c_ent * (f : ℝ) * (m : ℝ) * log 2 <
      max (H[X + Y ; μ] - H[X ; μ]) (H[X + Y * Z ; μ] - H[X ; μ]) := by
  intro f κ η c_ent
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hle
  push Not at hle
  have hadd : H[X + Y ; μ] - H[X ; μ] ≤ c_ent * (f : ℝ) * (m : ℝ) * log 2 :=
    le_trans (le_max_left _ _) hle
  have hmul : H[X + Y * Z ; μ] - H[X ; μ] ≤ c_ent * (f : ℝ) * (m : ℝ) * log 2 :=
    le_trans (le_max_right _ _) hle
  have hD_gt1 : (1 : ℝ) < (D.card : ℝ) := by exact_mod_cast (by omega : 1 < D.card)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_trans zero_lt_one hD_gt1
  have hq_gtD : (D.card : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hD_lt
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := lt_trans hD_gt1 hq_gtD
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_trans zero_lt_one hq_gt1
  have hlogD_pos : 0 < log (D.card : ℝ) := Real.log_pos hD_gt1
  have hlogq_pos : 0 < log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hlogD_lt : log (D.card : ℝ) < log (Fintype.card F : ℝ) :=
    Real.log_lt_log hD_pos hq_gtD
  have hκ_pos : 0 < κ := div_pos hlogD_pos hlogq_pos
  have hκ_lt1 : κ < 1 := (div_lt_one hlogq_pos).mpr hlogD_lt
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hκ_lt1]
  have hlogF : log (Fintype.card F : ℝ) = (f : ℝ) * log (2 : ℝ) := by
    have h2 := card_field_eq_pow_finrank 2 (F := F)
    rw [h2, Nat.cast_pow, Real.log_pow]
    norm_num
    rfl
  have hX_ent : H[X ; μ] ≤ (1 - η) * (f : ℝ) * (m : ℝ) * log (2 : ℝ) := by
    rw [hUnif.entropy_eq' (Set.toFinite _) hX, Set.ncard_coe_finset, card_cantorFinset,
      Nat.cast_pow, Real.log_pow]
    have h1 : (1 - η) * (f : ℝ) * (m : ℝ) * log (2 : ℝ) = (m : ℝ) * log (D.card : ℝ) := by
      have hκ_mul : κ * ((f : ℝ) * log (2 : ℝ)) = log (D.card : ℝ) := by
        dsimp only [κ]
        rw [← hlogF, div_mul_cancel₀ _ hlogq_pos.ne']
      have h1η : 1 - η = κ := by dsimp only [η]; ring
      rw [h1η]
      calc
        κ * (f : ℝ) * (m : ℝ) * log (2 : ℝ) = (m : ℝ) * (κ * ((f : ℝ) * log (2 : ℝ))) := by ring
        _ = (m : ℝ) * log (D.card : ℝ) := by rw [hκ_mul]
    linarith only [h1]
  have hfrost : ∀ (k : ℕ) (hk : k ≤ m), 1 ≤ k → ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + 0 * (m : ℝ)) := by
    intro k hk _ a
    let Fib : Finset (TruncPoly F m) := Finset.univ.filter (fun x => truncMap hk x = a)
    have hpre : (μ.map (truncMap hk ∘ X)).real {a} = (μ.map X).real (Fib : Set (TruncPoly F m)) := by
      rw [map_measureReal_apply (.comp .of_discrete hX) (.singleton a),
        map_measureReal_apply hX .of_discrete]
      congr 1; ext ω; simp [Fib]
    rw [hpre, isUniform_measureReal_finset hX hUnif Fib, card_cantorFinset]
    have hinter_eq : Fib ∩ cantorFinset D m =
        (cantorFinset D m).filter (fun x => truncMap hk x = a) := by
      ext x; simp [Fib, and_comm]
    rw [hinter_eq]
    have hcard_le : (((cantorFinset D m).filter (fun x => truncMap hk x = a)).card : ℝ) ≤
        (D.card : ℝ) ^ (m - k) := by
      exact_mod_cast card_filter_truncMap_cantorFinset_le D hk a
    have hdiv_le : (((cantorFinset D m).filter (fun x => truncMap hk x = a)).card : ℝ) /
        ((D.card ^ m : ℕ) : ℝ) ≤ (D.card : ℝ) ^ (-(k : ℝ)) := by
      rw [Nat.cast_pow]
      have hsplit : (D.card : ℝ) ^ m = (D.card : ℝ) ^ (m - k) * (D.card : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hsplit, Real.rpow_neg hD_pos.le, Real.rpow_natCast,
        div_le_iff₀ (mul_pos (pow_pos hD_pos _) (pow_pos hD_pos _))]
      calc
        (((cantorFinset D m).filter (fun x => truncMap hk x = a)).card : ℝ)
            ≤ (D.card : ℝ) ^ (m - k) := hcard_le
        _ = ((D.card : ℝ) ^ k)⁻¹ * ((D.card : ℝ) ^ (m - k) * (D.card : ℝ) ^ k) := by
              field_simp [(pow_pos hD_pos k).ne']
    have hq_eq_D : (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + 0 * (m : ℝ)) =
        (D.card : ℝ) ^ (-(k : ℝ)) := by
      rw [zero_mul, add_zero, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hD_pos]
      congr 1; dsimp only [κ]; field_simp [hlogq_pos.ne']
    rw [hq_eq_D]
    exact hdiv_le
  have hε_slack0 : (0 : ℝ) * (m : ℝ) + 2 ≤
      (κ ^ 2 * entropicDelta0 f η κ / 20) * (m : ℝ) := by
    simpa only [zero_mul, zero_add] using hm_slack
  obtain ⟨Bstar, d, E, γ, hmass, _, hd1, h2ef, _, htree⟩ :=
    theorem1_4b_entropic_approx_subring_classification_char2 hm hX hY hZ hind hYX hZX
      hη_pos hκ_pos hκ_lt1.le hε_slack0 hX_ent hfrost hadd hmul
  set L₀ : ℕ := Nat.ceil (entropicDelta0 f η κ * (m : ℝ))
  have hf_pos : 1 ≤ f := Module.finrank_pos
  have hL₀_le_m : L₀ ≤ m := by
    refine Nat.ceil_le.mpr ?_
    have h1 := entropicDelta0_mul_uMinFactor hf_pos η κ
    have h2 : min (η / 8) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h3 : (1 : ℝ) ≤ (uMinFactor f κ : ℝ) := by exact_mod_cast uMinFactor_pos hf_pos κ
    have h4 : 0 < entropicDelta0 f η κ := entropicDelta0_pos hf_pos hη_pos
    have hδ_le1 : entropicDelta0 f η κ ≤ 1 := by nlinarith only [h1, h2, h3, h4]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hδ_le1, hm_nn]
  have hL₀_ge : max 4 (D.card + 1) ≤ L₀ := by
    have hreal : ((max 4 (D.card + 1) : ℕ) : ℝ) ≤ (L₀ : ℝ) := by
      have h1 : ((max 4 (D.card + 1) : ℕ) : ℝ) = max (4 : ℝ) ((D.card : ℝ) + 1) := by
        push_cast; rfl
      rw [h1]
      exact le_trans hm_cantor (Nat.le_ceil _)
    exact_mod_cast hreal
  have hadm : isAdmissibleTreeParam d E :=
    (isAdmissibleTreeParam_iff_finrank_zmod 2 d E).mpr ⟨hd1, h2ef⟩
  have hlt := cantor_uniform_twisted_tree_mass_lt_half hL₀_le_m E γ D hD2 hD_nonaff hL₀_ge hadm
    Bstar htree
  rw [isUniform_measureReal_finset hX hUnif Bstar, card_cantorFinset, Nat.cast_pow] at hmass
  have hcard_fib : (Bstar ∩ cantorFinset D m).card ≤
      ((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card * D.card ^ (m - L₀) := by
    rw [Finset.card_eq_sum_card_image (truncMap hL₀_le_m)]
    calc
      ∑ y ∈ (Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m),
          ((Bstar ∩ cantorFinset D m).filter (fun x => truncMap hL₀_le_m x = y)).card
          ≤ ∑ _y ∈ (Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m), D.card ^ (m - L₀) := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact le_trans
              (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right))
              (card_filter_truncMap_cantorFinset_le D hL₀_le_m y)
      _ = ((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card * D.card ^ (m - L₀) := by
            simp [Finset.sum_const, smul_eq_mul]
  have hmass_proj : (1 : ℝ) / 2 ≤
      (((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card : ℝ) / ((D.card : ℝ) ^ L₀) := by
    have hreal : ((Bstar ∩ cantorFinset D m).card : ℝ) ≤
        (((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card : ℝ) *
          (D.card : ℝ) ^ (m - L₀) := by
      exact_mod_cast hcard_fib
    have hsplit : (D.card : ℝ) ^ m = (D.card : ℝ) ^ L₀ * (D.card : ℝ) ^ (m - L₀) := by
      rw [← pow_add, Nat.add_sub_cancel' hL₀_le_m]
    have hpow_m_pos : (0 : ℝ) < (D.card : ℝ) ^ m := pow_pos hD_pos m
    have hpow_L_pos : (0 : ℝ) < (D.card : ℝ) ^ L₀ := pow_pos hD_pos L₀
    have h1 : ((Bstar ∩ cantorFinset D m).card : ℝ) / (D.card : ℝ) ^ m ≤
        (((Bstar ∩ cantorFinset D m).image (truncMap hL₀_le_m)).card : ℝ) / (D.card : ℝ) ^ L₀ := by
      rw [div_le_div_iff₀ hpow_m_pos hpow_L_pos, hsplit]
      nlinarith only [hreal, hpow_L_pos]
    linarith only [hmass, h1]
  linarith only [hmass_proj, hlt]

end UniformCantorExpansion

end CharpEVSubrings

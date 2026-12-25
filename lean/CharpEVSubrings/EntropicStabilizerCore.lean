module

public import CharpSumProduct.TruncPolyRing
public import Mathlib.FieldTheory.Finite.Basic
public import PFR.TorsionEndgame
public import PFR.EntropyPFR
public import PFR.MoreRuzsaDist

/-!
# Entropic Approximate-Stabilizer Core (Theorem 1.4(a) & PFR / Markov / Frostman Core)

Unconditional formalization of the BSG-free entropic approximate-stabilizer engine and supporting
lemmas for `CharpEVSubrings.EntropicRingClassification`:
- Section 1 (`ProductAndUniformHelpers`): product-space independence/ident-distrib helpers and
  uniformity preservation under `AddMonoidHom` and products.
- Section 2 (`HomContraction`): `hom_add_entropy_diff_le`, `hom_rdist_le`,
  `proj_subgroup_log_card_ge`, `projTrunc_submodule_finrank_ge`.
- Section 3 (`ApproximateStabilizer`): `entropic_approx_stabilizer_hom_bound`,
  `entropic_approx_stabilizer_bound`, `entropic_approx_stabilizer_finrank_bound`.
- Section 4 (`MarkovGoodMultipliers`): `markov_half_mass_good_multipliers`.
- Section 5 (`FrostmanBounds`): `entropy_ge_neg_log_of_forall_le`,
  `frostman_entropy_lower_bound`, `frostman_entropy_lower_bound_prime`,
  `card_image_ge_of_forall_le`, `frostman_half_mass_proj_card_lower`.
- Section 6 (`TruncPolyEntropicPFR`): `truncPoly_entropic_pfr_all_primes` (`C_p = 64 p^3`, `σ_p = 2`)
  and `truncPoly_entropic_pfr_char2` (`C_2 = 6`, `σ_2 = 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real CharpSumProduct
open scoped BigOperators Pointwise

namespace CharpEVSubrings

universe uΩ uF

section ProductAndUniformHelpers

/-- Coordinate projections on a product probability space are independent. -/
lemma indepFun_comp_fst_snd {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → α} {Y : Ω₂ → β} :
    IndepFun (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) ⁻¹' s = (X ⁻¹' s) ×ˢ (Set.univ : Set Ω₂) := by
    ext ⟨a, b⟩; simp
  have h2 : (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) ⁻¹' t = (Set.univ : Set Ω₁) ×ˢ (Y ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  have h12 : (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) ⁻¹' s ∩ (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) ⁻¹' t =
      (X ⁻¹' s) ×ˢ (Y ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- The first coordinate projection on a product probability space is identically distributed to the
original random variable. -/
lemma identDistrib_comp_fst {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {X : Ω₁ → α} (hX : Measurable X) :
    IdentDistrib (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) X (μ₁.prod μ₂) μ₁ := by
  refine ⟨(hX.comp measurable_fst).aemeasurable, hX.aemeasurable, ?_⟩
  rw [← Measure.map_map hX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second coordinate projection on a product probability space is identically distributed to the
original random variable. -/
lemma identDistrib_comp_snd {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Y : Ω₂ → β} (hY : Measurable Y) :
    IdentDistrib (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) Y (μ₁.prod μ₂) μ₂ := by
  refine ⟨(hY.comp measurable_snd).aemeasurable, hY.aemeasurable, ?_⟩
  rw [← Measure.map_map hY measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- Negation preserves uniformity on an additive subgroup. -/
lemma isUniform_neg_subgroup {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup G] {H : AddSubgroup G} {U : Ω → G}
    (hU : IsUniform (H : Set G) U μ) : IsUniform (H : Set G) (-U) μ where
  eq_of_mem x hx y hy := by
    have hpre : ∀ z : G, (-U) ⁻¹' {z} = U ⁻¹' {-z} := fun z ↦ by
      ext ω; simp only [Set.mem_preimage, Pi.neg_apply, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
    rw [hpre x, hpre y]
    exact hU.eq_of_mem (H.neg_mem hx) (H.neg_mem hy)
  measure_preimage_compl := by
    have hpre : (-U) ⁻¹' (H : Set G)ᶜ = U ⁻¹' (H : Set G)ᶜ := by
      ext ω; simp
    rw [hpre]
    exact hU.measure_preimage_compl

/-- Pushing forward a uniform distribution on a finite additive subgroup `H ≤ G` by any
`AddMonoidHom φ : G →+ W` yields a uniform distribution on `H.map φ`. -/
lemma isUniform_map_addMonoidHom {Ω G W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {H : AddSubgroup G} {U : Ω → G} (hU_meas : Measurable U)
    (hU : IsUniform (H : Set G) U μ) (φ : G →+ W) :
    IsUniform ((H.map φ : AddSubgroup W) : Set W) (φ ∘ U) μ := by
  classical
  cases nonempty_fintype G
  let Hf : Finset G := (H : Set G).toFinite.toFinset
  have hHf_mem : ∀ g : G, g ∈ Hf ↔ g ∈ H := fun g ↦ by simp [Hf]
  refine ⟨?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂
    obtain ⟨s₁, hs₁, rfl⟩ := hy₁
    obtain ⟨s₂, hs₂, rfl⟩ := hy₂
    have hmeas_fib : ∀ y : W,
        μ ((φ ∘ U) ⁻¹' {y}) = ∑ a ∈ Hf.filter (fun g ↦ φ g = y), μ (U ⁻¹' {a}) := by
      intro y
      have hdecomp :
          (φ ∘ U) ⁻¹' {y} =
            (⋃ a ∈ Hf.filter (fun g ↦ φ g = y), U ⁻¹' {a}) ∪
              ((φ ∘ U) ⁻¹' {y} ∩ U ⁻¹' (H : Set G)ᶜ) := by
        ext ω
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_iUnion, exists_prop, Finset.mem_filter, hHf_mem, Set.mem_inter_iff,
          Set.mem_compl_iff, SetLike.mem_coe]
        by_cases hmem : U ω ∈ H
        · constructor
          · intro hφ; exact Or.inl ⟨U ω, ⟨hmem, hφ⟩, rfl⟩
          · rintro (⟨a, ⟨_, ha⟩, hUa⟩ | ⟨hφ, _⟩)
            · rwa [hUa]
            · exact hφ
        · exact ⟨fun hφ ↦ Or.inr ⟨hφ, hmem⟩, fun h ↦ by
            rcases h with ⟨a, ⟨ha, _⟩, hUa⟩ | ⟨hφ, _⟩
            · exact absurd (hUa ▸ ha) hmem
            · exact hφ⟩
      have hzero : μ ((φ ∘ U) ⁻¹' {y} ∩ U ⁻¹' (H : Set G)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right hU.measure_preimage_compl
      have hdisj_compl : Disjoint (⋃ a ∈ Hf.filter (fun g ↦ φ g = y), U ⁻¹' {a})
          ((φ ∘ U) ⁻¹' {y} ∩ U ⁻¹' (H : Set G)ᶜ) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, hHf_mem, Set.mem_preimage,
          Set.mem_singleton_iff] at h1
        obtain ⟨a, ⟨ha, _⟩, hUa⟩ := h1
        exact h2.2 (hUa ▸ ha)
      have hdisj_fib : Set.PairwiseDisjoint (Hf.filter (fun g ↦ φ g = y) : Set G)
          (fun a ↦ U ⁻¹' {a}) := by
        intro a₁ _ a₂ _ hne
        exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
      rw [hdecomp, measure_union hdisj_compl ((Measurable.comp .of_discrete hU_meas (.singleton y)).inter
        (hU_meas (.of_discrete))), hzero, add_zero,
        measure_biUnion_finset hdisj_fib (fun a _ ↦ hU_meas (.singleton a))]
    rw [hmeas_fib (φ s₁), hmeas_fib (φ s₂)]
    refine Finset.sum_bij (fun a _ ↦ a - s₁ + s₂) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, hHf_mem] at ha ⊢
      refine ⟨H.add_mem (H.sub_mem ha.1 hs₁) hs₂, ?_⟩
      simp [map_add, map_sub, ha.2]
    · intro a₁ _ a₂ _ h
      have h' : a₁ - s₁ = a₂ - s₁ := add_right_cancel h
      exact sub_left_injective h'
    · intro b hb
      simp only [Finset.mem_filter, hHf_mem] at hb
      refine ⟨b - s₂ + s₁, ?_, by abel⟩
      simp only [Finset.mem_filter, hHf_mem]
      refine ⟨H.add_mem (H.sub_mem hb.1 hs₂) hs₁, ?_⟩
      simp [map_add, map_sub, hb.2]
    · intro a ha
      simp only [Finset.mem_filter, hHf_mem] at ha
      exact hU.eq_of_mem ha.1 (H.add_mem (H.sub_mem ha.1 hs₁) hs₂)
  · refine measure_mono_null ?_ hU.measure_preimage_compl
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, Function.comp_apply] at hω ⊢
    intro hmem
    exact hω ⟨U ω, hmem, rfl⟩

/-- The pair of independent uniform random variables on additive subgroups `H₁, H₂` is uniform on
the product subgroup `H₁.prod H₂`. -/
lemma isUniform_prod_of_indep {Ω G₁ G₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup G₁] [MeasurableSpace G₁] [MeasurableSingletonClass G₁]
    [AddCommGroup G₂] [MeasurableSpace G₂] [MeasurableSingletonClass G₂]
    {H₁ : AddSubgroup G₁} {H₂ : AddSubgroup G₂} {U₁ : Ω → G₁} {U₂ : Ω → G₂}
    (hind : IndepFun U₁ U₂ μ)
    (hU₁ : IsUniform (H₁ : Set G₁) U₁ μ) (hU₂ : IsUniform (H₂ : Set G₂) U₂ μ) :
    IsUniform ((H₁.prod H₂ : AddSubgroup (G₁ × G₂)) : Set (G₁ × G₂))
      (fun ω ↦ (U₁ ω, U₂ ω)) μ := by
  refine ⟨?_, ?_⟩
  · intro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy
    have hpre : ∀ a : G₁, ∀ b : G₂, (fun ω ↦ (U₁ ω, U₂ ω)) ⁻¹' {(a, b)} =
        U₁ ⁻¹' {a} ∩ U₂ ⁻¹' {b} := fun a b ↦ by
      ext ω; simp [Prod.ext_iff]
    rw [hpre x₁ x₂, hpre y₁ y₂,
      hind.measure_inter_preimage_eq_mul {x₁} {x₂} (.singleton x₁) (.singleton x₂),
      hind.measure_inter_preimage_eq_mul {y₁} {y₂} (.singleton y₁) (.singleton y₂),
      hU₁.eq_of_mem hx.1 hy.1, hU₂.eq_of_mem hx.2 hy.2]
  · have hsub : (fun ω ↦ (U₁ ω, U₂ ω)) ⁻¹'
        ((H₁.prod H₂ : AddSubgroup (G₁ × G₂)) : Set (G₁ × G₂))ᶜ ⊆
        U₁ ⁻¹' (H₁ : Set G₁)ᶜ ∪ U₂ ⁻¹' (H₂ : Set G₂)ᶜ := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, AddSubgroup.mem_prod,
        not_and_or, Set.mem_union] at hω ⊢
      exact hω
    exact measure_mono_null hsub
      (measure_union_null hU₁.measure_preimage_compl hU₂.measure_preimage_compl)

end ProductAndUniformHelpers

section HomContraction

/-- **Homomorphism contraction of additive entropy difference**:
For any `AddMonoidHom φ : G →+ W` between countable discrete abelian groups and independent
`A, B : Ω → G` with finite range,
`H[φ ∘ A + φ ∘ B ; μ] - H[φ ∘ A ; μ] ≤ H[A + B ; μ] - H[A ; μ]`. -/
lemma hom_add_entropy_diff_le {Ω G W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    [AddCommGroup G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup W] [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (φ : G →+ W) {A B : Ω → G} [FiniteRange A] [FiniteRange B]
    (hA : Measurable A) (hB : Measurable B) (hind : IndepFun A B μ) :
    H[φ ∘ A + φ ∘ B ; μ] - H[φ ∘ A ; μ] ≤ H[A + B ; μ] - H[A ; μ] := by
  have hφ : Measurable φ := .of_discrete
  have hφA : Measurable (φ ∘ A) := hφ.comp hA
  have hAB : Measurable (A + B) := hA.add hB
  have hφAB_eq : φ ∘ A + φ ∘ B = φ ∘ (A + B) := by
    ext ω; simp [map_add]
  rw [hφAB_eq]
  have hφAB : Measurable (φ ∘ (A + B)) := hφ.comp hAB
  -- Submodularity on (A + B, B, φ ∘ (A + B)):
  have hsub : H[⟨A + B, ⟨B, φ ∘ (A + B)⟩⟩ ; μ] + H[φ ∘ (A + B) ; μ] ≤
      H[⟨A + B, φ ∘ (A + B)⟩ ; μ] + H[⟨B, φ ∘ (A + B)⟩ ; μ] :=
    entropy_triple_add_entropy_le μ hAB hB hφAB
  -- Bijection 1: ⟨A + B, ⟨B, φ ∘ (A + B)⟩⟩ ↔ ⟨A, B⟩
  have h1 : H[⟨A + B, ⟨B, φ ∘ (A + B)⟩⟩ ; μ] = H[⟨A, B⟩ ; μ] := by
    let f : G × G → G × (G × W) := fun p ↦ (p.1 + p.2, (p.2, φ (p.1 + p.2)))
    have hf : Function.Injective f := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨hsum, rfl, _⟩ := h
      exact Prod.ext (add_right_cancel hsum) rfl
    have hcomp : ⟨A + B, ⟨B, φ ∘ (A + B)⟩⟩ = f ∘ ⟨A, B⟩ := by ext ω <;> rfl
    rw [hcomp]
    exact entropy_comp_of_injective μ (hA.prodMk hB) f hf
  -- Bijection 2: ⟨A + B, φ ∘ (A + B)⟩ ↔ A + B
  have h2 : H[⟨A + B, φ ∘ (A + B)⟩ ; μ] = H[A + B ; μ] := by
    let f : G → G × W := fun g ↦ (g, φ g)
    have hf : Function.Injective f := fun _ _ h ↦ (Prod.mk.inj h).1
    have hcomp : ⟨A + B, φ ∘ (A + B)⟩ = f ∘ (A + B) := by ext ω <;> rfl
    rw [hcomp]
    exact entropy_comp_of_injective μ hAB f hf
  -- Bijection 3: ⟨B, φ ∘ (A + B)⟩ ↔ ⟨B, φ ∘ A⟩
  have h3 : H[⟨B, φ ∘ (A + B)⟩ ; μ] = H[⟨B, φ ∘ A⟩ ; μ] := by
    let f : G × W → G × W := fun p ↦ (p.1, p.2 + φ p.1)
    have hf : Function.Injective f := by
      intro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨rfl, hw⟩ := h
      exact Prod.ext rfl (add_right_cancel hw)
    have hcomp : ⟨B, φ ∘ (A + B)⟩ = f ∘ ⟨B, φ ∘ A⟩ := by
      ext ω
      · rfl
      · simp [f, map_add]
    rw [hcomp]
    exact entropy_comp_of_injective μ (hB.prodMk hφA) f hf
  have hind_AB : H[⟨A, B⟩ ; μ] = H[A ; μ] + H[B ; μ] :=
    hind.entropy_pair_eq_add hA hB
  have hind_BφA : H[⟨B, φ ∘ A⟩ ; μ] = H[B ; μ] + H[φ ∘ A ; μ] :=
    (hind.symm.comp measurable_id hφ).entropy_pair_eq_add hB hφA
  linarith

/-- **Homomorphism contraction of Ruzsa distance**:
For any `AddMonoidHom φ : G →+ W` between countable discrete abelian groups and finite-range
measurable random variables `A : Ω → G`, `B : Ω' → G`,
`d[φ ∘ A ; μ # φ ∘ B ; μ'] ≤ d[A ; μ # B ; μ']`. -/
lemma hom_rdist_le {Ω Ω' G W : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [AddCommGroup G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup W] [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (φ : G →+ W) {A : Ω → G} {B : Ω' → G} [FiniteRange A] [FiniteRange B]
    (hA : Measurable A) (hB : Measurable B) :
    d[φ ∘ A ; μ # φ ∘ B ; μ'] ≤ d[A ; μ # B ; μ'] := by
  let μP : Measure (Ω × Ω') := μ.prod μ'
  let A' : Ω × Ω' → G := A ∘ Prod.fst
  let B' : Ω × Ω' → G := B ∘ Prod.snd
  have hA' : Measurable A' := hA.comp measurable_fst
  have hB' : Measurable B' := hB.comp measurable_snd
  have hφ : Measurable φ := .of_discrete
  have hind : IndepFun A' B' μP := indepFun_comp_fst_snd
  have hidA : IdentDistrib A' A μP μ := identDistrib_comp_fst hA
  have hidB : IdentDistrib B' B μP μ' := identDistrib_comp_snd hB
  rw [← hidA.rdist_congr hidB, ← (hidA.comp hφ).rdist_congr (hidB.comp hφ)]
  rw [hind.rdist_eq hA' hB', (hind.comp hφ hφ).rdist_eq (hφ.comp hA') (hφ.comp hB')]
  have h1 := hom_add_entropy_diff_le φ hA' hB'.neg (hind.comp measurable_id measurable_neg)
  have h2 := hom_add_entropy_diff_le φ hB' hA'.neg (hind.symm.comp measurable_id measurable_neg)
  have heq1 : A' + -B' = A' - B' := (sub_eq_add_neg A' B').symm
  have heq2 : φ ∘ A' + φ ∘ (-B') = φ ∘ A' - φ ∘ B' := by
    ext ω; simp [sub_eq_add_neg]
  have heq3 : B' + -A' = -(A' - B') := by ext ω; simp; abel
  have heq4 : φ ∘ B' + φ ∘ (-A') = -(φ ∘ A' - φ ∘ B') := by
    ext ω; simp; abel
  rw [heq1, heq2] at h1
  rw [heq3, heq4, entropy_neg (hA'.sub hB'),
    entropy_neg ((hφ.comp hA').sub (hφ.comp hB'))] at h2
  linarith

/-- **Projected subgroup cardinality lower bound**:
For `H : AddSubgroup G`, uniform `U` on `H`, any `X : Ω → G`, and any `φ : G →+ W`,
`H[φ ∘ X ; μ] - 2 * d[X ; μ # U ; μU] ≤ log (Nat.card (H.map φ))`. -/
lemma proj_subgroup_log_card_ge {Ω ΩU G W : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩU]
    {μ : Measure Ω} {μU : Measure ΩU} [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup W] [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {H : AddSubgroup G} {X : Ω → G} {U : ΩU → G}
    (hX : Measurable X) (hU : Measurable U) (hUnif : IsUniform (H : Set G) U μU)
    (φ : G →+ W) :
    H[φ ∘ X ; μ] - 2 * d[X ; μ # U ; μU] ≤ log (Nat.card (H.map φ)) := by
  have hφ : Measurable φ := .of_discrete
  have hUnif_map : IsUniform ((H.map φ : AddSubgroup W) : Set W) (φ ∘ U) μU :=
    isUniform_map_addMonoidHom hU hUnif φ
  have hU_ent : H[φ ∘ U ; μU] = log (Nat.card (H.map φ)) := by
    rw [hUnif_map.entropy_eq' (Set.toFinite _) (hφ.comp hU), ← Nat.card_coe_set_eq,
      SetLike.coe_sort_coe]
  have hdiff : |H[φ ∘ X ; μ] - H[φ ∘ U ; μU]| ≤ 2 * d[φ ∘ X ; μ # φ ∘ U ; μU] :=
    diff_ent_le_rdist (hφ.comp hX) (hφ.comp hU)
  have hle_abs : H[φ ∘ X ; μ] - H[φ ∘ U ; μU] ≤ 2 * d[φ ∘ X ; μ # φ ∘ U ; μU] :=
    (le_abs_self _).trans hdiff
  have hrdist : d[φ ∘ X ; μ # φ ∘ U ; μU] ≤ d[X ; μ # U ; μU] :=
    hom_rdist_le φ hX hU
  linarith

/-- Specialization of `proj_subgroup_log_card_ge` to `projTrunc` on a `ZMod p`-submodule
`H ≤ TruncPoly F m`:
`H[truncMap hr ∘ X ; μ] - 2 * d[X ; μ # U ; μU] ≤ finrank (H.map (projTrunc hr)) * log p`. -/
lemma projTrunc_submodule_finrank_ge {Ω ΩU F : Type*} {p m r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace ΩU] {μ : Measure Ω} {μU : Measure ΩU}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [Fact p.Prime] [Field F] [Fintype F] [Algebra (ZMod p) F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    [MeasurableSpace (TruncPoly F r)] [MeasurableSingletonClass (TruncPoly F r)]
    (hr : r ≤ m) (H : Submodule (ZMod p) (TruncPoly F m))
    {X : Ω → TruncPoly F m} {U : ΩU → TruncPoly F m}
    (hX : Measurable X) (hU : Measurable U)
    (hUnif : IsUniform (H : Set (TruncPoly F m)) U μU) :
    H[truncMap hr ∘ X ; μ] - 2 * d[X ; μ # U ; μU] ≤
      (Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) : ℝ) * log p := by
  let φ : TruncPoly F m →+ TruncPoly F r := (projTrunc (K := ZMod p) hr).toAddMonoidHom
  have hbound := proj_subgroup_log_card_ge (μ := μ) (μU := μU) (H := H.toAddSubgroup) hX hU hUnif φ
  have hmap_eq : (H.toAddSubgroup.map φ : Set (TruncPoly F r)) =
      (H.map (projTrunc (K := ZMod p) hr) : Set (TruncPoly F r)) := by
    ext y; simp [φ]
  have hcard : Nat.card (H.toAddSubgroup.map φ) =
      p ^ Module.finrank (ZMod p) (H.map (projTrunc (K := ZMod p) hr)) := by
    have hnat : Nat.card (H.toAddSubgroup.map φ) =
        Nat.card (H.map (projTrunc (K := ZMod p) hr)) := by
      rw [← SetLike.coe_sort_coe, ← SetLike.coe_sort_coe, hmap_eq]
    rw [hnat, natCard_submodule_eq_pow_finrank, ZMod.card]
  rw [hcard, Nat.cast_pow, Real.log_pow] at hbound
  exact hbound

end HomContraction

section ApproximateStabilizer

/-- **General 5-line entropic approximate-stabilizer bound** (exact constants `1` and `2`, valid for
ANY `AddMonoidHom φ : G →+ G` on a finite abelian group `G`):
for `U` uniform on `H : AddSubgroup G`, independent copies `X₁, X₂ ~ X` and `U₁, U₂ ~ U`:
`H[U₁ + φ ∘ U₂ ; μU2] - H[U₁ ; μU2] ≤ (H[X₁ + φ ∘ X₂ ; μX] - H[X₁ ; μX]) + 2 * d[X ; μ # U ; μU]`. -/
theorem entropic_approx_stabilizer_hom_bound {Ω ΩU ΩX ΩU2 G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩU] [MeasurableSpace ΩX] [MeasurableSpace ΩU2]
    {μ : Measure Ω} {μU : Measure ΩU} {μX : Measure ΩX} {μU2 : Measure ΩU2}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μU2]
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (H : AddSubgroup G) (φ : G →+ G)
    {X : Ω → G} {U : ΩU → G} {X₁ X₂ : ΩX → G} {U₁ U₂ : ΩU2 → G}
    (hX : Measurable X) (hU : Measurable U)
    (hUnif : IsUniform (H : Set G) U μU)
    (hindX : IndepFun X₁ X₂ μX) (hidX₁ : IdentDistrib X₁ X μX μ) (hidX₂ : IdentDistrib X₂ X μX μ)
    (hindU : IndepFun U₁ U₂ μU2) (hidU₁ : IdentDistrib U₁ U μU2 μU)
    (hidU₂ : IdentDistrib U₂ U μU2 μU) :
    H[U₁ + φ ∘ U₂ ; μU2] - H[U₁ ; μU2] ≤
      (H[X₁ + φ ∘ X₂ ; μX] - H[X₁ ; μX]) + 2 * d[X ; μ # U ; μU] := by
  have hφ : Measurable φ := .of_discrete
  let μX_law : Measure G := μ.map X
  let μU_law : Measure G := μU.map U
  have hμX_law : IsProbabilityMeasure μX_law := ⟨by simp [μX_law, Measure.map_apply hX .univ]⟩
  have hμU_law : IsProbabilityMeasure μU_law := ⟨by simp [μU_law, Measure.map_apply hU .univ]⟩
  let μs : Fin 4 → Measure G := ![μX_law, μX_law, μU_law, μU_law]
  have hμs : ∀ i : Fin 4, IsProbabilityMeasure (μs i) := fun i ↦ by
    fin_cases i
    · exact hμX_law
    · exact hμX_law
    · exact hμU_law
    · exact hμU_law
  obtain ⟨Ω₄, mΩ₄, μ₄, W, hμ₄, hW_ind, hW_prop⟩ :=
    independent_copies'_finiteRange (fun _ : Fin 4 ↦ (id : G → G)) (fun _ ↦ measurable_id) μs
  have hWm : ∀ i : Fin 4, Measurable (W i) := fun i ↦ (hW_prop i).1
  have hid_idX : IdentDistrib (id : G → G) X μX_law μ :=
    ⟨measurable_id.aemeasurable, hX.aemeasurable, Measure.map_id⟩
  have hid_idU : IdentDistrib (id : G → G) U μU_law μU :=
    ⟨measurable_id.aemeasurable, hU.aemeasurable, Measure.map_id⟩
  have hW0X : IdentDistrib (W 0) X μ₄ μ := (hW_prop 0).2.1.trans hid_idX
  have hW1X : IdentDistrib (W 1) X μ₄ μ := (hW_prop 1).2.1.trans hid_idX
  have hW2U : IdentDistrib (W 2) U μ₄ μU := (hW_prop 2).2.1.trans hid_idU
  have hW3U : IdentDistrib (W 3) U μ₄ μU := (hW_prop 3).2.1.trans hid_idU
  have hind_01 : IndepFun (W 0) (W 1) μ₄ := hW_ind.indepFun (by decide : (0 : Fin 4) ≠ 1)
  have hind_23 : IndepFun (W 2) (W 3) μ₄ := hW_ind.indepFun (by decide : (2 : Fin 4) ≠ 3)
  have hind_02 : IndepFun (W 0) (W 2) μ₄ := hW_ind.indepFun (by decide : (0 : Fin 4) ≠ 2)
  have hind_13 : IndepFun (W 1) (W 3) μ₄ := hW_ind.indepFun (by decide : (1 : Fin 4) ≠ 3)
  -- Line 1: H[W 2 + φ ∘ W 3] ≤ H[(W 0 + φ ∘ W 1) + (W 2 + φ ∘ W 3)]
  have hind_Xsum_Usum : IndepFun (W 0 + φ ∘ W 1) (W 2 + φ ∘ W 3) μ₄ := by
    let S₁ : Finset (Fin 4) := {0, 1}
    let S₂ : Finset (Fin 4) := {2, 3}
    have hdisj : Disjoint S₁ S₂ := by decide
    let g₁ : (S₁ → G) → G := fun f ↦ f ⟨0, by decide⟩ + φ (f ⟨1, by decide⟩)
    let g₂ : (S₂ → G) → G := fun f ↦ f ⟨2, by decide⟩ + φ (f ⟨3, by decide⟩)
    have h1 : W 0 + φ ∘ W 1 = g₁ ∘ (fun ω (i : S₁) ↦ W i.1 ω) := by ext ω; rfl
    have h2 : W 2 + φ ∘ W 3 = g₂ ∘ (fun ω (i : S₂) ↦ W i.1 ω) := by ext ω; rfl
    rw [h1, h2]
    exact hW_ind.finsets_comp' hdisj hWm .of_discrete .of_discrete
  have hline1 : H[W 2 + φ ∘ W 3 ; μ₄] ≤ H[(W 0 + φ ∘ W 1) + (W 2 + φ ∘ W 3) ; μ₄] :=
    (le_max_right _ _).trans
      (max_entropy_le_entropy_add ((hWm 0).add (hφ.comp (hWm 1)))
        ((hWm 2).add (hφ.comp (hWm 3))) hind_Xsum_Usum)
  -- Line 2: KVM on (W 0 + W 2, φ ∘ W 1, φ ∘ W 3)
  have hind_triple1 : iIndepFun ![W 0 + W 2, φ ∘ W 1, φ ∘ W 3] μ₄ := by
    let S : Fin 3 → Finset (Fin 4) := ![{0, 2}, {1}, {3}]
    have hdisj : (Set.univ : Set (Fin 3)).PairwiseDisjoint S := by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, S]
    let g : (i : Fin 3) → (S i → G) → G := fun i f ↦
      if h0 : i = 0 then f ⟨0, by subst h0; decide⟩ + f ⟨2, by subst h0; decide⟩
      else if h1 : i = 1 then φ (f ⟨1, by subst h1; decide⟩)
      else φ (f ⟨3, by
        have h2 : i = 2 := by fin_cases i <;> simp_all
        subst h2; decide⟩)
    have hcomp := hW_ind.finsets_comp S hdisj hWm g (fun _ ↦ .of_discrete)
    have heq : (fun j a ↦ g j fun i ↦ W i.1 a) = ![W 0 + W 2, φ ∘ W 1, φ ∘ W 3] := by
      funext i
      fin_cases i <;> ext ω <;> simp [g]
    rwa [heq] at hcomp
  have hline2 :
      H[(W 0 + W 2) + (φ ∘ W 1) + (φ ∘ W 3) ; μ₄] - H[(W 0 + W 2) + (φ ∘ W 1) ; μ₄] ≤
        H[φ ∘ W 1 + φ ∘ W 3 ; μ₄] - H[φ ∘ W 1 ; μ₄] :=
    kaimanovich_vershik hind_triple1 ((hWm 0).add (hWm 2)) (hφ.comp (hWm 1)) (hφ.comp (hWm 3))
  -- Line 3: Homomorphism contraction on (W 1, W 3)
  have hline3 : H[φ ∘ W 1 + φ ∘ W 3 ; μ₄] - H[φ ∘ W 1 ; μ₄] ≤ H[W 1 + W 3 ; μ₄] - H[W 1 ; μ₄] :=
    hom_add_entropy_diff_le φ (hWm 1) (hWm 3) hind_13
  -- Line 4: KVM on (φ ∘ W 1, W 0, W 2)
  have hind_triple2 : iIndepFun ![φ ∘ W 1, W 0, W 2] μ₄ := by
    let ι : Fin 3 → Fin 4 := ![1, 0, 2]
    have hι : Function.Injective ι := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [ι]
    have hpre := hW_ind.precomp hι
    let fs : Fin 3 → G → G := ![φ, id, id]
    have hfs : ∀ i : Fin 3, Measurable (fs i) := fun i ↦ by
      fin_cases i
      · exact hφ
      · exact measurable_id
      · exact measurable_id
    have hcomp := hpre.comp fs hfs
    have heq : (fun i ↦ fs i ∘ W (ι i)) = ![φ ∘ W 1, W 0, W 2] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hline4 :
      H[(φ ∘ W 1) + W 0 + W 2 ; μ₄] - H[(φ ∘ W 1) + W 0 ; μ₄] ≤
        H[W 0 + W 2 ; μ₄] - H[W 0 ; μ₄] :=
    kaimanovich_vershik hind_triple2 (hφ.comp (hWm 1)) (hWm 0) (hWm 2)
  -- Normalize all sum expressions to common forms:
  have hsum_eq1 : (W 0 + φ ∘ W 1) + (W 2 + φ ∘ W 3) = (W 0 + W 2) + (φ ∘ W 1) + (φ ∘ W 3) := by
    ext ω; simp; abel
  have hsum_eq2 : (W 0 + W 2) + (φ ∘ W 1) = (W 0 + φ ∘ W 1) + W 2 := by
    ext ω; simp; abel
  have hsum_eq3 : (φ ∘ W 1) + W 0 = W 0 + φ ∘ W 1 := by
    ext ω; simp; abel
  rw [hsum_eq1] at hline1
  have hline2' :
      H[(W 0 + W 2) + (φ ∘ W 1) + (φ ∘ W 3) ; μ₄] - H[(W 0 + φ ∘ W 1) + W 2 ; μ₄] ≤
        H[φ ∘ W 1 + φ ∘ W 3 ; μ₄] - H[φ ∘ W 1 ; μ₄] := by
    simpa [hsum_eq2] using hline2
  rw [hsum_eq3] at hline4
  -- Line 5: Identify entropies with X₁, X₂, U₁, U₂ and 2 * d[X # U] using -U ~ U:
  have hUnif2 : IsUniform (H : Set G) (W 2) μ₄ := hUnif.of_identDistrib hW2U.symm .of_discrete
  have hnegU2 : IdentDistrib (-W 2) (W 2) μ₄ μ₄ :=
    IdentDistrib.of_isUniform (hWm 2).neg (hWm 2) (isUniform_neg_subgroup hUnif2) hUnif2
  have hind_0neg2 : IndepFun (W 0) (-W 2) μ₄ := hind_02.comp measurable_id measurable_neg
  have hXW_add_eq_sub : H[W 0 + W 2 ; μ₄] = H[W 0 - W 2 ; μ₄] := by
    have hid_sum : IdentDistrib (W 0 + (-W 2)) (W 0 + W 2) μ₄ μ₄ :=
      (IdentDistrib.refl (hWm 0).aemeasurable).add hnegU2 hind_0neg2 hind_02
    have hsub_eq : W 0 + (-W 2) = W 0 - W 2 := (sub_eq_add_neg _ _).symm
    rw [hsub_eq] at hid_sum
    exact hid_sum.entropy_congr.symm
  have hrdist_02 : d[W 0 ; μ₄ # W 2 ; μ₄] =
      H[W 0 - W 2 ; μ₄] - H[W 0 ; μ₄] / 2 - H[W 2 ; μ₄] / 2 :=
    hind_02.rdist_eq (hWm 0) (hWm 2)
  have hW13_eq_02 : H[W 1 + W 3 ; μ₄] = H[W 0 + W 2 ; μ₄] := by
    have hid : IdentDistrib (W 1 + W 3) (W 0 + W 2) μ₄ μ₄ :=
      (hW1X.trans hW0X.symm).add (hW3U.trans hW2U.symm) hind_13 hind_02
    exact hid.entropy_congr
  have hW1_eq_0 : H[W 1 ; μ₄] = H[W 0 ; μ₄] := (hW1X.trans hW0X.symm).entropy_congr
  have hXsum_eq : H[W 0 + φ ∘ W 1 ; μ₄] = H[X₁ + φ ∘ X₂ ; μX] := by
    have hid : IdentDistrib (W 0 + φ ∘ W 1) (X₁ + φ ∘ X₂) μ₄ μX :=
      (hW0X.trans hidX₁.symm).add ((hW1X.trans hidX₂.symm).comp hφ)
        (hind_01.comp measurable_id hφ) (hindX.comp measurable_id hφ)
    exact hid.entropy_congr
  have hUsum_eq : H[W 2 + φ ∘ W 3 ; μ₄] = H[U₁ + φ ∘ U₂ ; μU2] := by
    have hid : IdentDistrib (W 2 + φ ∘ W 3) (U₁ + φ ∘ U₂) μ₄ μU2 :=
      (hW2U.trans hidU₁.symm).add ((hW3U.trans hidU₂.symm).comp hφ)
        (hind_23.comp measurable_id hφ) (hindU.comp measurable_id hφ)
    exact hid.entropy_congr
  have hX0_eq : H[W 0 ; μ₄] = H[X₁ ; μX] := (hW0X.trans hidX₁.symm).entropy_congr
  have hU2_eq : H[W 2 ; μ₄] = H[U₁ ; μU2] := (hW2U.trans hidU₁.symm).entropy_congr
  have hd_eq : d[W 0 ; μ₄ # W 2 ; μ₄] = d[X ; μ # U ; μU] := hW0X.rdist_congr hW2U
  linarith

/-- **Theorem 1.4(a) (Entropic Approximate-Stabilizer Bound, exact constants `1` and `2`)**:
For any finite commutative ring `R`, additive subgroup `H ≤ R`, random variables `X`, uniform `U`
on `H`, and **ANY `b : R`** (units AND zero-divisors alike!), with independent copies
`X₁, X₂ ~ X` and `U₁, U₂ ~ U`:
`H[U₁ + (b * ·) ∘ U₂ ; μU2] - H[U₁ ; μU2] ≤ (H[X₁ + (b * ·) ∘ X₂ ; μX] - H[X₁ ; μX]) + 2 * d[X ; μ # U ; μU]`. -/
theorem entropic_approx_stabilizer_bound {Ω ΩU ΩX ΩU2 R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩU] [MeasurableSpace ΩX] [MeasurableSpace ΩU2]
    {μ : Measure Ω} {μU : Measure ΩU} {μX : Measure ΩX} {μU2 : Measure ΩU2}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μU]
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μU2]
    [CommRing R] [Finite R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (H : AddSubgroup R) (b : R)
    {X : Ω → R} {U : ΩU → R} {X₁ X₂ : ΩX → R} {U₁ U₂ : ΩU2 → R}
    (hX : Measurable X) (hU : Measurable U)
    (hUnif : IsUniform (H : Set R) U μU)
    (hindX : IndepFun X₁ X₂ μX) (hidX₁ : IdentDistrib X₁ X μX μ) (hidX₂ : IdentDistrib X₂ X μX μ)
    (hindU : IndepFun U₁ U₂ μU2) (hidU₁ : IdentDistrib U₁ U μU2 μU)
    (hidU₂ : IdentDistrib U₂ U μU2 μU) :
    H[U₁ + (b * ·) ∘ U₂ ; μU2] - H[U₁ ; μU2] ≤
      (H[X₁ + (b * ·) ∘ X₂ ; μX] - H[X₁ ; μX]) + 2 * d[X ; μ # U ; μU] :=
  entropic_approx_stabilizer_hom_bound H (AddMonoidHom.mulLeft b) hX hU hUnif
    hindX hidX₁ hidX₂ hindU hidU₁ hidU₂

/-- **Theorem 1.4(a) Finrank Form on `TruncPoly F m`**:
For `H : Submodule (ZMod p) (TruncPoly F m)`, uniform `U` on `H`, and ANY `b : TruncPoly F m`
(units AND zero-divisors alike!), with independent copies `X₁, X₂ ~ X`:
`((finrank (H ⊔ mulSub b H) - finrank H : ℕ) : ℝ) * log p ≤ (H[X₁ + (b * ·) ∘ X₂] - H[X₁]) + 2 * d[X # U]`. -/
theorem entropic_approx_stabilizer_finrank_bound {Ω ΩU ΩX F : Type*} {p m : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace ΩU] [MeasurableSpace ΩX]
    {μ : Measure Ω} {μU : Measure ΩU} {μX : Measure ΩX}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μU] [IsProbabilityMeasure μX]
    [Fact p.Prime] [Field F] [Fintype F] [Algebra (ZMod p) F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    (H : Submodule (ZMod p) (TruncPoly F m)) (b : TruncPoly F m)
    {X : Ω → TruncPoly F m} {U : ΩU → TruncPoly F m} {X₁ X₂ : ΩX → TruncPoly F m}
    (hX : Measurable X) (hU : Measurable U)
    (hUnif : IsUniform (H : Set (TruncPoly F m)) U μU)
    (hindX : IndepFun X₁ X₂ μX) (hidX₁ : IdentDistrib X₁ X μX μ) (hidX₂ : IdentDistrib X₂ X μX μ) :
    ((Module.finrank (ZMod p) (H ⊔ mulSub (F := ZMod p) b H : Submodule (ZMod p) (TruncPoly F m)) -
        Module.finrank (ZMod p) H : ℕ) : ℝ) * log p ≤
      (H[X₁ + (b * ·) ∘ X₂ ; μX] - H[X₁ ; μX]) + 2 * d[X ; μ # U ; μU] := by
  let μU2 : Measure (ΩU × ΩU) := μU.prod μU
  let U₁ : ΩU × ΩU → TruncPoly F m := U ∘ Prod.fst
  let U₂ : ΩU × ΩU → TruncPoly F m := U ∘ Prod.snd
  have hU₁ : Measurable U₁ := hU.comp measurable_fst
  have hU₂ : Measurable U₂ := hU.comp measurable_snd
  have hindU : IndepFun U₁ U₂ μU2 := indepFun_comp_fst_snd
  have hidU₁ : IdentDistrib U₁ U μU2 μU := identDistrib_comp_fst hU
  have hidU₂ : IdentDistrib U₂ U μU2 μU := identDistrib_comp_snd hU
  have hU₁_unif : IsUniform (H : Set (TruncPoly F m)) U₁ μU2 :=
    hUnif.of_identDistrib hidU₁.symm .of_discrete
  have hU₂_unif : IsUniform (H : Set (TruncPoly F m)) U₂ μU2 :=
    hUnif.of_identDistrib hidU₂.symm .of_discrete
  let ψ : TruncPoly F m × TruncPoly F m →+ TruncPoly F m :=
    { toFun := fun q ↦ q.1 + b * q.2
      map_zero' := by simp
      map_add' := fun q₁ q₂ ↦ by dsimp; ring }
  have hpair_unif :
      IsUniform ((H.toAddSubgroup.prod H.toAddSubgroup : AddSubgroup _) :
        Set (TruncPoly F m × TruncPoly F m)) (fun ω ↦ (U₁ ω, U₂ ω)) μU2 :=
    isUniform_prod_of_indep hindU hU₁_unif hU₂_unif
  have hsum_unif_map :
      IsUniform (((H.toAddSubgroup.prod H.toAddSubgroup).map ψ : AddSubgroup _) :
        Set (TruncPoly F m)) (ψ ∘ fun ω ↦ (U₁ ω, U₂ ω)) μU2 :=
    isUniform_map_addMonoidHom (hU₁.prodMk hU₂) hpair_unif ψ
  have hmap_carrier :
      (((H.toAddSubgroup.prod H.toAddSubgroup).map ψ : AddSubgroup (TruncPoly F m)) :
        Set (TruncPoly F m)) =
      ((H ⊔ mulSub (F := ZMod p) b H : Submodule (ZMod p) (TruncPoly F m)) :
        Set (TruncPoly F m)) := by
    ext z
    simp only [SetLike.mem_coe, AddSubgroup.mem_map, AddSubgroup.mem_prod,
      Submodule.mem_toAddSubgroup, Prod.exists, Submodule.mem_sup, mulSub, Submodule.mem_map,
      LinearMap.mulLeft_apply, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, b * y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  have hsum_fn : (ψ ∘ fun ω ↦ (U₁ ω, U₂ ω)) = U₁ + (b * ·) ∘ U₂ := by ext ω; rfl
  rw [hmap_carrier, hsum_fn] at hsum_unif_map
  have hUsum_ent : H[U₁ + (b * ·) ∘ U₂ ; μU2] =
      (Module.finrank (ZMod p)
        (H ⊔ mulSub (F := ZMod p) b H : Submodule (ZMod p) (TruncPoly F m)) : ℝ) * log p := by
    rw [hsum_unif_map.entropy_eq' (Set.toFinite _) (hU₁.add (.comp .of_discrete hU₂)),
      ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
      natCard_submodule_eq_pow_finrank, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hU₁_ent : H[U₁ ; μU2] = (Module.finrank (ZMod p) H : ℝ) * log p := by
    rw [hU₁_unif.entropy_eq' (Set.toFinite _) hU₁, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
      natCard_submodule_eq_pow_finrank, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Module.finrank (ZMod p) H ≤
      Module.finrank (ZMod p)
        (H ⊔ mulSub (F := ZMod p) b H : Submodule (ZMod p) (TruncPoly F m)) :=
    Submodule.finrank_mono le_sup_left
  have hmain := entropic_approx_stabilizer_bound H.toAddSubgroup b hX hU hUnif
    hindX hidX₁ hidX₂ hindU hidU₁ hidU₂
  rw [hUsum_ent, hU₁_ent] at hmain
  rw [Nat.cast_sub hmono, sub_mul]
  exact hmain

end ApproximateStabilizer

section MarkovGoodMultipliers

private lemma measureReal_finset_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] (s : Finset α) :
    ν.real (s : Set α) = ∑ a ∈ s, ν.real {a} := by
  have hbi : (s : Set α) = ⋃ a ∈ s, ({a} : Set α) := by ext x; simp
  have hdisj : Set.PairwiseDisjoint (s : Set α) (fun a : α ↦ ({a} : Set α)) := by
    intro a₁ _ a₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  rw [hbi, measureReal_def, measure_biUnion_finset hdisj (fun a _ ↦ .singleton a),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- **Conditioning + Markov good-multiplier selection**:
Given jointly independent `X, Y, Z : Ω → R` on a finite commutative ring `R` with `Y ~ X` and
`H[X + Y * Z ; μ] - H[X ; μ] ≤ Δ`, there exists `Bstar : Finset R` such that:
1. `(μ.map X).real (Bstar : Set R) ≥ 1 / 2`,
2. every `b ∈ Bstar` lies in the support `(μ.map X).real {b} > 0`, and
3. every `b ∈ Bstar` satisfies `H[X + (b * ·) ∘ Z ; μ] - H[X ; μ] ≤ 2 * Δ`. -/
theorem markov_half_mass_good_multipliers {Ω R : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [CommRing R] [Finite R] [DecidableEq R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    {X Y Z : Ω → R} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : iIndepFun ![X, Y, Z] μ) (hYX : IdentDistrib Y X μ μ)
    {Δ : ℝ} (hΔ : H[X + Y * Z ; μ] - H[X ; μ] ≤ Δ) :
    ∃ Bstar : Finset R,
      (1 : ℝ) / 2 ≤ (μ.map X).real (Bstar : Set R) ∧
      (∀ b ∈ Bstar, 0 < (μ.map X).real {b}) ∧
      (∀ b ∈ Bstar, H[X + (b * ·) ∘ Z ; μ] - H[X ; μ] ≤ 2 * Δ) := by
  classical
  cases nonempty_fintype R
  have hm3 : ∀ i : Fin 3, Measurable (![X, Y, Z] i) := fun i ↦ by fin_cases i <;> assumption
  have hYZ : Measurable (Y * Z) :=
    (Measurable.of_discrete (f := fun p : R × R ↦ p.1 * p.2)).comp (hY.prodMk hZ)
  have hXYZ : Measurable (X + Y * Z) := hX.add hYZ
  have hXbZ : ∀ b : R, Measurable (X + (b * ·) ∘ Z) := fun b ↦
    hX.add (.comp .of_discrete hZ)
  -- Step 1: For each b with μ(Y⁻¹{b}) ≠ 0, conditioned distribution of X + Y * Z is X + b * Z.
  have hcond_ent : ∀ b : R, μ (Y ⁻¹' {b}) ≠ 0 →
      H[X + Y * Z | Y ← b ; μ] = H[X + (b * ·) ∘ Z ; μ] := by
    intro b hne
    have hind_Y_XbZ : IndepFun Y (X + (b * ·) ∘ Z) μ := by
      let S₁ : Finset (Fin 3) := {1}
      let S₂ : Finset (Fin 3) := {0, 2}
      have hdisj : Disjoint S₁ S₂ := by decide
      let g₁ : (S₁ → R) → R := fun f ↦ f ⟨1, by decide⟩
      let g₂ : (S₂ → R) → R := fun f ↦ f ⟨0, by decide⟩ + b * f ⟨2, by decide⟩
      have h1 : Y = g₁ ∘ (fun ω (i : S₁) ↦ (![X, Y, Z] i.1) ω) := by ext ω; rfl
      have h2 : X + (b * ·) ∘ Z = g₂ ∘ (fun ω (i : S₂) ↦ (![X, Y, Z] i.1) ω) := by ext ω; rfl
      rw [h1, h2]
      exact hind.finsets_comp' hdisj hm3 .of_discrete .of_discrete
    have hmap_eq : (μ[|Y ⁻¹' {b}]).map (X + Y * Z) = μ.map (X + (b * ·) ∘ Z) := by
      ext s hs
      rw [Measure.map_apply hXYZ hs, Measure.map_apply (hXbZ b) hs, cond_apply (hY (.singleton b))]
      have hinter : Y ⁻¹' {b} ∩ (X + Y * Z) ⁻¹' s = Y ⁻¹' {b} ∩ (X + (b * ·) ∘ Z) ⁻¹' s := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply,
          Pi.mul_apply, Function.comp_apply]
        constructor <;> rintro ⟨hYb, hs'⟩ <;> exact ⟨hYb, by simpa [hYb] using hs'⟩
      rw [hinter, hind_Y_XbZ.measure_inter_preimage_eq_mul {b} s (.singleton b) hs,
        ← mul_assoc, ENNReal.inv_mul_cancel hne (measure_ne_top μ _), one_mul]
    have hid_cond : IdentDistrib (X + Y * Z) (X + (b * ·) ∘ Z) (μ[|Y ⁻¹' {b}]) μ :=
      ⟨hXYZ.aemeasurable, (hXbZ b).aemeasurable, hmap_eq⟩
    exact hid_cond.entropy_congr
  -- Step 2: Expand H[X + Y * Z | Y ; μ] ≤ H[X + Y * Z ; μ].
  have hcond_le : H[X + Y * Z | Y ; μ] ≤ H[X + Y * Z ; μ] :=
    condEntropy_le_entropy μ hXYZ hY
  rw [condEntropy_eq_sum_fintype (X + Y * Z) Y μ hY] at hcond_le
  have hp_eq : ∀ b : R, μ.real (Y ⁻¹' {b}) = (μ.map X).real {b} := fun b ↦ by
    rw [← map_measureReal_apply hY (.singleton b), hYX.map_eq]
  have hsum_ent :
      ∑ b : R, (μ.map X).real {b} * H[X + (b * ·) ∘ Z ; μ] ≤ H[X + Y * Z ; μ] := by
    refine le_trans (le_of_eq ?_) hcond_le
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hp_eq b]
    by_cases h0 : μ (Y ⁻¹' {b}) = 0
    · simp [measureReal_def, h0]
    · rw [hcond_ent b h0]
  -- Step 3: Subtract H[X ; μ] and check termwise nonnegativity.
  let p : R → ℝ := fun b ↦ (μ.map X).real {b}
  let f : R → ℝ := fun b ↦ H[X + (b * ·) ∘ Z ; μ] - H[X ; μ]
  have hprobX : IsProbabilityMeasure (μ.map X) := ⟨by simp [Measure.map_apply hX .univ]⟩
  have hsum_p : ∑ b : R, p b = 1 := by
    change ∑ b : R, (μ.map X).real {b} = 1
    simp
  have hexp_le : ∑ b : R, p b * f b ≤ Δ := by
    have hsplit : ∑ b : R, p b * f b =
        (∑ b : R, p b * H[X + (b * ·) ∘ Z ; μ]) - (∑ b : R, p b) * H[X ; μ] := by
      simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsplit, hsum_p, one_mul]
    linarith
  have hf_nonneg : ∀ b : R, 0 ≤ f b := by
    intro b
    have hind_XZ : IndepFun X ((b * ·) ∘ Z) μ :=
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 2)).comp measurable_id .of_discrete
    have hle := (le_max_left H[X ; μ] H[(b * ·) ∘ Z ; μ]).trans
      (max_entropy_le_entropy_add hX (.comp .of_discrete hZ) hind_XZ)
    dsimp [f]
    linarith
  have hp_nonneg : ∀ b : R, 0 ≤ p b := fun _ ↦ ENNReal.toReal_nonneg
  have hΔ_nonneg : 0 ≤ Δ := le_trans (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp_nonneg b) (hf_nonneg b)) hexp_le
  -- Step 4: Finite Markov inequality on Bstar.
  let Bstar : Finset R := Finset.univ.filter (fun b : R ↦ 0 < p b ∧ f b ≤ 2 * Δ)
  let Bad : Finset R := Finset.univ.filter (fun b : R ↦ 0 < p b ∧ 2 * Δ < f b)
  refine ⟨Bstar, ?_, ?_, ?_⟩
  · rw [measureReal_finset_eq_sum]
    by_contra hlt
    push Not at hlt
    have hdisj : Disjoint Bstar Bad := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Bstar, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      linarith
    have hunion_sum : ∑ b ∈ Bstar, p b + ∑ b ∈ Bad, p b = 1 := by
      rw [← Finset.sum_union hdisj, ← hsum_p]
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbnot ↦ ?_
      by_contra hpne
      have hppos : 0 < p b := lt_of_le_of_ne (hp_nonneg b) (Ne.symm hpne)
      rcases le_or_gt (f b) (2 * Δ) with hle | hgt
      · exact hbnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hppos, hle⟩))
      · exact hbnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hppos, hgt⟩))
    have hbad_gt : (1 : ℝ) / 2 < ∑ b ∈ Bad, p b := by linarith
    have hbad_ne : Bad.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hbad_gt
      linarith
    have hstrict : (∑ b ∈ Bad, p b) * (2 * Δ) < ∑ b ∈ Bad, p b * f b := by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum_of_nonempty hbad_ne fun b hb ↦ ?_
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact mul_lt_mul_of_pos_left hb.2 hb.1
    have hsub_le : ∑ b ∈ Bad, p b * f b ≤ ∑ b : R, p b * f b :=
      Finset.sum_le_univ_sum_of_nonneg (fun b ↦ mul_nonneg (hp_nonneg b) (hf_nonneg b))
    have hΔ_le : Δ ≤ (∑ b ∈ Bad, p b) * (2 * Δ) := by nlinarith
    linarith
  · intro b hb
    exact (Finset.mem_filter.mp hb).2.1
  · intro b hb
    exact (Finset.mem_filter.mp hb).2.2

end MarkovGoodMultipliers

section FrostmanBounds

/-- General entropy lower bound from a uniform upper bound `M` on point masses:
if `∀ a, (μ.map Y).real {a} ≤ M`, then `-log M ≤ H[Y ; μ]`. -/
lemma entropy_ge_neg_log_of_forall_le {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Y : Ω → α} (hY : Measurable Y) {M : ℝ}
    (hle : ∀ a : α, (μ.map Y).real {a} ≤ M) :
    -log M ≤ H[Y ; μ] := by
  have hprob : IsProbabilityMeasure (μ.map Y) := ⟨by simp [Measure.map_apply hY .univ]⟩
  rw [entropy_eq_sum, tsum_fintype]
  have hsum_one : ∑ a : α, (μ.map Y).real {a} = 1 := by simp
  calc
    -log M = (∑ a : α, (μ.map Y).real {a}) * (-log M) := by rw [hsum_one, one_mul]
    _ = ∑ a : α, (μ.map Y).real {a} * (-log M) := Finset.sum_mul _ _ _
    _ ≤ ∑ a : α, negMulLog ((μ.map Y).real {a}) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      set pa := (μ.map Y).real {a}
      rcases eq_or_ne pa 0 with h0 | hne
      · simp [h0, negMulLog]
      · have hpos : 0 < pa := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        have hlog : log pa ≤ log M := Real.log_le_log hpos (hle a)
        simp only [negMulLog]
        nlinarith

/-- **Max-ball Frostman entropy lower bound** on `TruncPoly F m`:
if every fiber of `truncMap hk ∘ X` has mass at most `q^{-(κ k) + ε m}`, then
`H[truncMap hk ∘ X ; μ] ≥ (κ * k - ε * m) * log q`. -/
lemma frostman_entropy_lower_bound {Ω F : Type*} {m k : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    [MeasurableSpace (TruncPoly F k)] [MeasurableSingletonClass (TruncPoly F k)]
    (hk : k ≤ m) {X : Ω → TruncPoly F m} (hX : Measurable X) {κ ε : ℝ}
    (hfrost : ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ))) :
    (κ * (k : ℝ) - ε * (m : ℝ)) * log (Fintype.card F) ≤ H[truncMap hk ∘ X ; μ] := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := entropy_ge_neg_log_of_forall_le (.comp .of_discrete hX) hfrost
  rw [Real.log_rpow hq_pos] at h
  linarith

/-- Prime-field form of `frostman_entropy_lower_bound` with `f = Module.finrank (ZMod p) F`:
`H[truncMap hk ∘ X ; μ] ≥ (κ * k - ε * m) * f * log p`. -/
lemma frostman_entropy_lower_bound_prime {Ω F : Type*} {p m k : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fact p.Prime] [Field F] [Fintype F] [Algebra (ZMod p) F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    [MeasurableSpace (TruncPoly F k)] [MeasurableSingletonClass (TruncPoly F k)]
    (hk : k ≤ m) {X : Ω → TruncPoly F m} (hX : Measurable X) {κ ε : ℝ}
    (hfrost : ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ))) :
    (κ * (k : ℝ) - ε * (m : ℝ)) * (Module.finrank (ZMod p) F : ℝ) * log p ≤
      H[truncMap hk ∘ X ; μ] := by
  have h := frostman_entropy_lower_bound hk hX hfrost
  have hcardF : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    have h1 := natCard_submodule_eq_pow_finrank (⊤ : Submodule (ZMod p) F)
    rw [ZMod.card p, finrank_top] at h1
    have h2 : Nat.card (⊤ : Submodule (ZMod p) F) = Fintype.card F := by
      rw [Nat.card_congr (Submodule.topEquiv (R := ZMod p) (M := F)).toEquiv,
        Nat.card_eq_fintype_card]
    exact h2.symm.trans h1
  rw [hcardF, Nat.cast_pow, Real.log_pow] at h
  linarith

/-- General projected image cardinality lower bound from mass `c` and max-ball bound `M > 0`:
if `(μ.map X).real Bstar ≥ c` and `∀ a, (μ.map (f ∘ X)).real {a} ≤ M`, then
`c / M ≤ (Bstar.image f).card`. -/
lemma card_image_ge_of_forall_le {Ω R α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype R] [Fintype α] [DecidableEq α]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : R → α) {X : Ω → R} (hX : Measurable X) (Bstar : Finset R)
    {c M : ℝ} (hM : 0 < M)
    (hmass : c ≤ (μ.map X).real (Bstar : Set R))
    (hle : ∀ a : α, (μ.map (f ∘ X)).real {a} ≤ M) :
    c / M ≤ ((Bstar.image f).card : ℝ) := by
  have hf : Measurable f := .of_discrete
  have hmono : (μ.map X).real (Bstar : Set R) ≤
      (μ.map (f ∘ X)).real ((Bstar.image f : Finset α) : Set α) := by
    rw [map_measureReal_apply hX .of_discrete,
      map_measureReal_apply (hf.comp hX) .of_discrete]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_preimage, Function.comp_apply, Finset.mem_coe, Finset.mem_image] at hω ⊢
    exact ⟨X ω, hω, rfl⟩
  have hprob_img : IsFiniteMeasure (μ.map (f ∘ X)) := by
    have : IsProbabilityMeasure (μ.map (f ∘ X)) :=
      ⟨by simp [Measure.map_apply (hf.comp hX) .univ]⟩
    infer_instance
  have hsum : (μ.map (f ∘ X)).real ((Bstar.image f : Finset α) : Set α) ≤
      ((Bstar.image f).card : ℝ) * M := by
    rw [measureReal_finset_eq_sum]
    calc
      ∑ a ∈ Bstar.image f, (μ.map (f ∘ X)).real {a}
        ≤ ∑ _a ∈ Bstar.image f, M := Finset.sum_le_sum fun a _ ↦ hle a
      _ = ((Bstar.image f).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hM]
  linarith

/-- **Max-ball Frostman projected cardinality lower bound on a half-mass set `Bstar`**:
if `(μ.map X).real Bstar ≥ 1 / 2` and `∀ a, (μ.map (truncMap hk ∘ X)).real {a} ≤ q^{-(κ k) + ε m}`,
then `((Bstar.image (truncMap hk)).card : ℝ) ≥ (1 / 2) * q^{κ k - ε m}`. -/
lemma frostman_half_mass_proj_card_lower {Ω F : Type*} {m k : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F] [DecidableEq F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    [MeasurableSpace (TruncPoly F k)] [MeasurableSingletonClass (TruncPoly F k)]
    (hk : k ≤ m) {X : Ω → TruncPoly F m} (hX : Measurable X) (Bstar : Finset (TruncPoly F m))
    {κ ε : ℝ}
    (hmass : (1 : ℝ) / 2 ≤ (μ.map X).real (Bstar : Set (TruncPoly F m)))
    (hfrost : ∀ a : TruncPoly F k,
      (μ.map (truncMap hk ∘ X)).real {a} ≤
        (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ))) :
    (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) ≤
      ((Bstar.image (truncMap hk)).card : ℝ) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ)) :=
    Real.rpow_pos_of_pos hq_pos _
  have h := card_image_ge_of_forall_le (truncMap hk) hX Bstar hM_pos hmass hfrost
  have hinv : ((1 : ℝ) / 2) / ((Fintype.card F : ℝ) ^ (-(κ * (k : ℝ)) + ε * (m : ℝ))) =
      (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (κ * (k : ℝ) - ε * (m : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
    congr 2
    ring
  rwa [hinv] at h

end FrostmanBounds

section TruncPolyEntropicPFR

/-- Self Ruzsa distance is at most twice the distance to the negation:
`d[Z ; μ # Z ; μ] ≤ 2 * d[Z ; μ # -Z ; μ]`. -/
lemma rdist_self_le_two_rdist_neg {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Z : Ω → G} [FiniteRange Z] (hZ : Measurable Z) :
    d[Z ; μ # Z ; μ] ≤ 2 * d[Z ; μ # -Z ; μ] := by
  have htri : d[Z ; μ # Z ; μ] ≤ d[Z ; μ # -Z ; μ] + d[-Z ; μ # Z ; μ] :=
    rdist_triangle hZ hZ.neg hZ
  have hsym : d[-Z ; μ # Z ; μ] = d[Z ; μ # -Z ; μ] := rdist_symm
  linarith

/-- For independent identically distributed `Z, Z'`, `d[Z # -Z] = H[Z + Z'] - H[Z]`. -/
lemma rdist_neg_eq_entropy_add_sub {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Z Z' : Ω → G} [FiniteRange Z] [FiniteRange Z']
    (hZ : Measurable Z) (hZ' : Measurable Z') (hind : IndepFun Z Z' μ)
    (hid : IdentDistrib Z Z' μ μ) :
    d[Z ; μ # -Z ; μ] = H[Z + Z' ; μ] - H[Z ; μ] := by
  have hid_neg : IdentDistrib (-Z) (-Z') μ μ := hid.comp measurable_neg
  have hind_neg : IndepFun Z (-Z') μ := hind.comp measurable_id measurable_neg
  rw [IdentDistrib.rdist_congr_right hZ.aemeasurable hid_neg,
    hind_neg.rdist_eq hZ hZ'.neg, sub_neg_eq_add, entropy_neg hZ', ← hid.entropy_congr]
  ring

/-- Convert any additive subgroup of `TruncPoly F m` in characteristic `p` into a
`ZMod p`-submodule with the exact same carrier. -/
def addSubgroupToZModSubmodule {p m : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    [Algebra (ZMod p) F] (H : AddSubgroup (TruncPoly F m)) :
    Submodule (ZMod p) (TruncPoly F m) where
  carrier := (H : Set (TruncPoly F m))
  add_mem' ha hb := H.add_mem ha hb
  zero_mem' := H.zero_mem
  smul_mem' c x hx := by
    have hsmul : c • x = c.val • x := by
      ext k
      change c • x.coeff k = (c.val • x).coeff k
      have h1 : (c.val • x).coeff k = c.val • x.coeff k := rfl
      rw [h1, Algebra.smul_def, nsmul_eq_mul]
      congr 1
      calc
        algebraMap (ZMod p) F c = algebraMap (ZMod p) F (c.val : ZMod p) := by
          rw [ZMod.natCast_zmod_val]
        _ = (c.val : F) := map_natCast _ _
    rw [hsmul]
    exact H.nsmul_mem hx c.val

/-- **Entropic PFR on `TruncPoly F m` for all primes `p ≥ 2`** (`C_p = 64 p^3`, `σ_p = 2`,
unconditional via `PFR.TorsionEndgame.dist_of_X_U_H_le`):
from `H[X + X' ; μ] - H[X ; μ] ≤ Δ`, produces `H : Submodule (ZMod p) (TruncPoly F m)` and
uniform `U` on `H` with `d[X ; μ # U ; μU] ≤ 2 * (64 * p^3) * Δ`. -/
theorem truncPoly_entropic_pfr_all_primes {Ω : Type uΩ} {F : Type uF} {p m : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fact p.Prime] [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    {X X' : Ω → TruncPoly F m} (hX : Measurable X) (hX' : Measurable X')
    (hind : IndepFun X X' μ) (hid : IdentDistrib X X' μ μ)
    {Δ : ℝ} (hadd : H[X + X' ; μ] - H[X ; μ] ≤ Δ) :
    ∃ (H : Submodule (ZMod p) (TruncPoly F m)) (ΩU : Type uF)
      (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → TruncPoly F m),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set (TruncPoly F m)) U μU ∧
      d[X ; μ # U ; μU] ≤ 2 * (64 * (p : ℝ) ^ 3) * Δ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have htorsion : ∀ x : TruncPoly F m, p • x = 0 := fun x ↦ by
    ext k
    change p • x.coeff k = 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let μX : Measure (TruncPoly F m) := μ.map X
  have hμX : IsProbabilityMeasure μX := ⟨by simp [μX, Measure.map_apply hX .univ]⟩
  have hid_id : IdentDistrib (id : TruncPoly F m → TruncPoly F m) X μX μ :=
    ⟨measurable_id.aemeasurable, hX.aemeasurable, Measure.map_id⟩
  let : MeasureSpace (TruncPoly F m) := ⟨μX⟩
  obtain ⟨H0, ΩU, mΩU, hμU, U, hUnif, hU_meas, hdist⟩ :=
    dist_of_X_U_H_le (G := TruncPoly F m) hp htorsion (Ω := TruncPoly F m) (X := id) measurable_id
  let H : Submodule (ZMod p) (TruncPoly F m) := addSubgroupToZModSubmodule H0
  have hUnifH : IsUniform (H : Set (TruncPoly F m)) U mΩU.volume := hUnif
  have hd_self : d[X ; μ # X ; μ] ≤ 2 * Δ := by
    have h1 := rdist_self_le_two_rdist_neg (μ := μ) hX
    have h2 := rdist_neg_eq_entropy_add_sub hX hX' hind hid
    linarith
  have hd_XU : d[X ; μ # U ; mΩU.volume] ≤ 2 * (64 * (p : ℝ) ^ 3) * Δ := by
    rw [← hid_id.rdist_congr_left hU_meas.aemeasurable]
    calc
      d[(id : TruncPoly F m → TruncPoly F m) ; μX # U ; mΩU.volume]
        ≤ 64 * (p : ℝ) ^ 3 * d[(id : TruncPoly F m → TruncPoly F m) ; μX #
            (id : TruncPoly F m → TruncPoly F m) ; μX] := hdist
      _ = 64 * (p : ℝ) ^ 3 * d[X ; μ # X ; μ] := by rw [hid_id.rdist_congr hid_id]
      _ ≤ 64 * (p : ℝ) ^ 3 * (2 * Δ) :=
          mul_le_mul_of_nonneg_left hd_self (by positivity)
      _ = 2 * (64 * (p : ℝ) ^ 3) * Δ := by ring
  exact ⟨H, ΩU, mΩU.toMeasurableSpace, mΩU.volume, U, hμU, hU_meas, hUnifH, hd_XU⟩

/-- **Entropic PFR on `TruncPoly F m` in characteristic `2`** (`C_2 = 6`, `σ_2 = 1`,
unconditional via `PFR.EntropyPFR.entropic_PFR_conjecture`):
from `H[X + X' ; μ] - H[X ; μ] ≤ Δ`, produces `H : Submodule (ZMod 2) (TruncPoly F m)` and
uniform `U` on `H` with `d[X ; μ # U ; μU] ≤ 6 * Δ`. -/
theorem truncPoly_entropic_pfr_char2 {Ω : Type uΩ} {F : Type uF} {m : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [MeasurableSpace (TruncPoly F m)] [MeasurableSingletonClass (TruncPoly F m)]
    {X X' : Ω → TruncPoly F m} (hX : Measurable X) (hX' : Measurable X')
    (hind : IndepFun X X' μ) (hid : IdentDistrib X X' μ μ)
    {Δ : ℝ} (hadd : H[X + X' ; μ] - H[X ; μ] ≤ Δ) :
    ∃ (H : Submodule (ZMod 2) (TruncPoly F m)) (ΩU : Type uF)
      (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → TruncPoly F m),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set (TruncPoly F m)) U μU ∧
      d[X ; μ # U ; μU] ≤ 6 * Δ := by
  let μX : Measure (TruncPoly F m) := μ.map X
  have hμX : IsProbabilityMeasure μX := ⟨by simp [μX, Measure.map_apply hX .univ]⟩
  have hid_id : IdentDistrib (id : TruncPoly F m → TruncPoly F m) X μX μ :=
    ⟨measurable_id.aemeasurable, hX.aemeasurable, Measure.map_id⟩
  let : MeasureSpace (TruncPoly F m) := ⟨μX⟩
  let pkg : refPackage (TruncPoly F m) (TruncPoly F m) (TruncPoly F m) := {
    X₀₁ := id
    X₀₂ := id
    hmeas1 := measurable_id
    hmeas2 := measurable_id
    η := 1 / 9
    hη := by norm_num
    hη' := by norm_num
  }
  obtain ⟨H, ΩU, mΩU, U, hμU, hU_meas, hUnif, _, hdist, _⟩ :=
    entropic_PFR_conjecture pkg rfl
  have hnegX : -X = X := by
    ext ω k
    change -(X ω).coeff k = (X ω).coeff k
    exact CharTwo.neg_eq ((X ω).coeff k)
  have hd_self : d[X ; μ # X ; μ] ≤ Δ := by
    have h2 := rdist_neg_eq_entropy_add_sub hX hX' hind hid
    rw [hnegX] at h2
    linarith
  have hd_XU : d[X ; μ # U ; mΩU.volume] ≤ 6 * Δ := by
    rw [← hid_id.rdist_congr_left hU_meas.aemeasurable]
    calc
      d[(id : TruncPoly F m → TruncPoly F m) ; μX # U ; mΩU.volume]
        ≤ 6 * d[(id : TruncPoly F m → TruncPoly F m) ; μX #
            (id : TruncPoly F m → TruncPoly F m) ; μX] := hdist
      _ = 6 * d[X ; μ # X ; μ] := by rw [hid_id.rdist_congr hid_id]
      _ ≤ 6 * Δ := by linarith
  exact ⟨H, ΩU, mΩU.toMeasurableSpace, mΩU.volume, U, hμU, hU_meas, hUnif, hd_XU⟩

end TruncPolyEntropicPFR

end CharpEVSubrings

module

public import CharpSumProduct.TruncPolyRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace CharpEVSubrings

open CharpSumProduct
open scoped BigOperators Pointwise

section IdealFlag

variable {A : Type*} [CommRing A]

/-- The underlying additive subgroup of an ideal-flag construction: the supremum (finite sum)
of the images of ideals `I j ⊴ S j` inside `A`. -/
def idealFlagAddSubgroup {r : ℕ} (S : Fin r → Subring A) (I : ∀ j, Ideal (S j)) :
    AddSubgroup A :=
  ⨆ j : Fin r, (I j).toAddSubgroup.map (S j).subtype.toAddMonoidHom

lemma idealFlagAddSubgroup_mul_mem {r : ℕ} (S : Fin r → Subring A) (hS : Monotone S)
    (I : ∀ j, Ideal (S j)) {x y : A}
    (hx : x ∈ idealFlagAddSubgroup S I) (hy : y ∈ idealFlagAddSubgroup S I) :
    x * y ∈ idealFlagAddSubgroup S I := by
  have hmul_left : ∀ j : Fin r, ∀ b ∈ I j,
      ∀ z ∈ idealFlagAddSubgroup S I, z * (b : A) ∈ idealFlagAddSubgroup S I := by
    intro j b hb z hz
    refine AddSubgroup.iSup_induction
      (fun i : Fin r => (I i).toAddSubgroup.map (S i).subtype.toAddMonoidHom)
      (C := fun w => w * (b : A) ∈ idealFlagAddSubgroup S I) hz ?_ ?_ ?_
    · intro i a ha
      rcases ha with ⟨a', ha', rfl⟩
      rcases le_total i j with hij | hji
      · have ha_j : (a' : A) ∈ S j := hS hij a'.2
        have hprod : (⟨(a' : A), ha_j⟩ : S j) * b ∈ I j := (I j).mul_mem_left _ hb
        exact AddSubgroup.mem_iSup_of_mem j ⟨_, hprod, rfl⟩
      · have hb_i : (b : A) ∈ S i := hS hji b.2
        have hprod : a' * (⟨(b : A), hb_i⟩ : S i) ∈ I i := (I i).mul_mem_right _ ha'
        exact AddSubgroup.mem_iSup_of_mem i ⟨_, hprod, rfl⟩
    · simp
    · intro z₁ z₂ ih₁ ih₂
      rw [add_mul]
      exact (idealFlagAddSubgroup S I).add_mem ih₁ ih₂
  refine AddSubgroup.iSup_induction
    (fun j : Fin r => (I j).toAddSubgroup.map (S j).subtype.toAddMonoidHom)
    (C := fun w => x * w ∈ idealFlagAddSubgroup S I) hy ?_ ?_ ?_
  · intro j b hb
    rcases hb with ⟨b', hb', rfl⟩
    exact hmul_left j b' hb' x hx
  · simp
  · intro y₁ y₂ ih₁ ih₂
    rw [mul_add]
    exact (idealFlagAddSubgroup S I).add_mem ih₁ ih₂

/-- **Theorem 1.2 (Ideal-flag subring construction)**: For any ascending chain of subrings
`S : Fin r → Subring A` (`i ≤ j → S i ≤ S j`) of a commutative ring `A` and ideals
`I : ∀ j, Ideal (S j)` with `I ⟨0, hr⟩ = ⊤`, the sum of images `⨆ j, I j` is a genuine
unital `Subring A`. -/
def idealFlagSubring {r : ℕ} (hr : 0 < r) (S : Fin r → Subring A) (hS : Monotone S)
    (I : ∀ j, Ideal (S j)) (hI0 : I ⟨0, hr⟩ = ⊤) : Subring A where
  toAddSubgroup := idealFlagAddSubgroup S I
  one_mem' := by
    refine AddSubgroup.mem_iSup_of_mem ⟨0, hr⟩ ⟨1, ?_, rfl⟩
    rw [hI0]
    trivial
  mul_mem' hx hy := idealFlagAddSubgroup_mul_mem S hS I hx hy

theorem idealFlagSubring_isSubring {r : ℕ} (hr : 0 < r) (S : Fin r → Subring A) (hS : Monotone S)
    (I : ∀ j, Ideal (S j)) (hI0 : I ⟨0, hr⟩ = ⊤) :
    ∃ R : Subring A, R.toAddSubgroup = idealFlagAddSubgroup S I :=
  ⟨idealFlagSubring hr S hS I hI0, rfl⟩

/-- **Proposition 1.2(a) (Non-unital ideal-flag closure for arbitrary `n_j ≥ 0`)**:
Without assuming `I 0 = ⊤` (i.e., even when `n₁ > 0` and `1 ∉ S`), `idealFlagAddSubgroup S I`
is closed under `0`, subtraction, and multiplication (forming a non-unital subring of `A`). -/
theorem idealFlagAddSubgroup_closed_sub_mul {r : ℕ} (S : Fin r → Subring A) (hS : Monotone S)
    (I : ∀ j, Ideal (S j)) :
    (0 : A) ∈ idealFlagAddSubgroup S I ∧
    (∀ x ∈ idealFlagAddSubgroup S I, ∀ y ∈ idealFlagAddSubgroup S I,
      x - y ∈ idealFlagAddSubgroup S I ∧ x * y ∈ idealFlagAddSubgroup S I) :=
  ⟨(idealFlagAddSubgroup S I).zero_mem, fun _ hx _ hy =>
    ⟨(idealFlagAddSubgroup S I).sub_mem hx hy, idealFlagAddSubgroup_mul_mem S hS I hx hy⟩⟩

end IdealFlag

section BasicTruncPolyObjects

/-- The monomial `t^k` inside `TruncPoly F m` (zero if `k ≥ m`). -/
def monomial {F : Type*} [Zero F] [One F] (m k : ℕ) : TruncPoly F m :=
  ⟨fun j => if j.1 = k then 1 else 0⟩

/-- The uniformizer `t` inside `TruncPoly F m`. -/
def tVar (F : Type*) [Zero F] [One F] (m : ℕ) : TruncPoly F m :=
  monomial m 1

@[simp] lemma monomial_coeff {F : Type*} [Zero F] [One F] (m k : ℕ) (j : Fin m) :
    (monomial (F := F) m k).coeff j = if j.1 = k then 1 else 0 := rfl

@[simp] lemma tVar_coeff {F : Type*} [Zero F] [One F] (m : ℕ) (j : Fin m) :
    (tVar F m).coeff j = if j.1 = 1 then 1 else 0 := rfl

lemma monomial_mul_coeff {F : Type*} [CommRing F] {m k : ℕ}
    (x : TruncPoly F m) (j : Fin m) :
    (monomial (F := F) m k * x).coeff j =
      if h : k ≤ j.1 then x.coeff ⟨j.1 - k, by omega⟩ else 0 := by
  rw [TruncPoly.mul_coeff]
  by_cases h : k ≤ j.1
  · have hkm : k < m := lt_of_le_of_lt h j.2
    let ik : Fin m := ⟨k, hkm⟩
    let ijk : Fin m := ⟨j.1 - k, by omega⟩
    simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ik]
    · rw [Finset.sum_eq_single ijk]
      · simp [ik, ijk, Nat.add_sub_of_le h]
      · intro l _ hne
        have hcond : ik.1 + l.1 ≠ j.1 := by
          intro heq
          apply hne
          ext
          dsimp [ik, ijk] at heq ⊢
          omega
        simp [hcond]
      · intro hmem; exact absurd (Finset.mem_univ ijk) hmem
    · intro i _ hne
      refine Finset.sum_eq_zero fun l _ => ?_
      have hik : i.1 ≠ k := fun heq => hne (Fin.ext heq)
      simp [monomial_coeff, hik]
    · intro hmem; exact absurd (Finset.mem_univ ik) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases hik : i.1 = k
    · have hcond : i.1 + l.1 ≠ j.1 := by omega
      simp [hcond]
    · simp [monomial_coeff, hik]

lemma tVar_mul_coeff {F : Type*} [CommRing F] {m : ℕ}
    (x : TruncPoly F m) (j : Fin m) :
    (tVar F m * x).coeff j =
      if h : 1 ≤ j.1 then x.coeff ⟨j.1 - 1, by omega⟩ else 0 :=
  monomial_mul_coeff x j

lemma monomial_mul_monomial {F : Type*} [CommRing F] {m a b : ℕ} :
    monomial (F := F) m a * monomial (F := F) m b = monomial (F := F) m (a + b) := by
  ext j
  rw [monomial_mul_coeff, monomial_coeff]
  by_cases ha : a ≤ j.1
  · simp only [ha, ↓reduceDIte, monomial_coeff]
    by_cases h : j.1 - a = b
    · have hj : j.1 = a + b := by omega
      simp [hj]
    · have hj : j.1 ≠ a + b := by omega
      simp [h, hj]
  · have hj : j.1 ≠ a + b := by omega
    simp [ha, hj]

/-- The even-power subring `F[[t^2]]/(t^m)` as a genuine `Subring (TruncPoly F m)`. -/
def evenSubring (F : Type*) [CommRing F] (m : ℕ) : Subring (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, ¬ (2 ∣ j.1) → x.coeff j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  neg_mem' ha j hj := by simp [ha j hj]
  one_mem' := one_mem_sharpSubring 2
  mul_mem' ha hb := mul_mem_sharpSubring 2 ha hb

@[simp] lemma mem_evenSubring {F : Type*} [CommRing F] {m : ℕ} {x : TruncPoly F m} :
    x ∈ evenSubring F m ↔ ∀ j : Fin m, ¬ (2 ∣ j.1) → x.coeff j = 0 :=
  Iff.rfl

instance instDecidablePredCoordSub {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    (P : Fin m → Prop) [DecidablePred P] :
    DecidablePred (· ∈ coordSub (F := F) P) :=
  fun x => show Decidable (∀ j : Fin m, ¬ P j → x.coeff j = 0) from inferInstance

/-- Cardinality of a coordinate-mask submodule `coordSub P` over a finite field `F`. -/
lemma card_coordSub {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (P : Fin m → Prop) [DecidablePred P] :
    Fintype.card (coordSub (F := F) P) = (Fintype.card F) ^ (Finset.univ.filter P).card := by
  let e : coordSub (F := F) P ≃ ({j : Fin m // P j} → F) :=
    { toFun := fun x j => x.1.coeff j.1
      invFun := fun f =>
        ⟨⟨fun j => if h : P j then f ⟨j, h⟩ else 0⟩, fun j hj => by simp [hj]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext j
        by_cases h : P j
        · simp [h]
        · simp [h, hx j h]
      right_inv := fun f => by
        funext ⟨j, hj⟩
        simp [hj] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype]

/-- Number of even indices `< n` is `(n + 1) / 2`. -/
lemma card_even_lt (n : ℕ) :
    (Finset.univ.filter (fun j : Fin n => 2 ∣ j.1)).card = (n + 1) / 2 := by
  let e : {j : Fin n // 2 ∣ j.1} ≃ Fin ((n + 1) / 2) :=
    { toFun := fun j => ⟨j.1.1 / 2, by have := j.1.2; omega⟩
      invFun := fun k => ⟨⟨2 * k.1, by have := k.2; omega⟩, dvd_mul_right 2 k.1⟩
      left_inv := fun ⟨⟨j, hj⟩, h2⟩ => by
        apply Subtype.ext
        ext
        exact Nat.mul_div_cancel' h2
      right_inv := fun ⟨k, hk⟩ => by
        ext
        dsimp
        omega }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- `filtIdeal r` is closed under multiplication by arbitrary elements of `TruncPoly F m`. -/
lemma mul_mem_filtIdeal_right {K F : Type*} [CommSemiring K] [CommRing F] [Algebra K F]
    {m r : ℕ} (a : TruncPoly F m) {x : TruncPoly F m}
    (hx : x ∈ (filtIdeal (K := K) r : Submodule K (TruncPoly F m))) :
    a * x ∈ (filtIdeal (K := K) r : Submodule K (TruncPoly F m)) := by
  intro j hj
  exact coeff_mul_eq_zero_of_lower_zero (s := 0) (k := r)
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) hx j (by simpa using hj)

lemma mul_mem_filtIdeal_mul {K F : Type*} [CommSemiring K] [CommRing F] [Algebra K F]
    {m a b : ℕ} {x y : TruncPoly F m}
    (hx : x ∈ (filtIdeal (K := K) a : Submodule K (TruncPoly F m)))
    (hy : y ∈ (filtIdeal (K := K) b : Submodule K (TruncPoly F m))) :
    x * y ∈ (filtIdeal (K := K) (a + b) : Submodule K (TruncPoly F m)) := by
  intro j hj
  exact coeff_mul_eq_zero_of_lower_zero hx hy j hj

end BasicTruncPolyObjects

section TwoStepFlag

/-- Concrete 2-step ideal-flag subring `S_m = F[[t^2]]/(t^m) + t^{m/2} R_m` inside
`TruncPoly F m`. Its elements have vanishing odd coefficients strictly below `m / 2`. -/
def twoStepFlagSubring (F : Type*) [CommRing F] (m : ℕ) : Subring (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, j.1 < m / 2 → ¬ (2 ∣ j.1) → x.coeff j = 0}
  add_mem' ha hb j hj hodd := by simp [ha j hj hodd, hb j hj hodd]
  zero_mem' _ _ _ := rfl
  neg_mem' ha j hj hodd := by simp [ha j hj hodd]
  one_mem' j _ hodd := by
    have hj0 : j.1 ≠ 0 := by
      intro h0
      exact hodd (by rw [h0]; exact dvd_zero 2)
    simp [hj0]
  mul_mem' {a b} ha hb k hk hodd := by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · by_cases hi : 2 ∣ i.1
      · have hjodd : ¬ (2 ∣ j.1) := by
          intro hj
          exact hodd (by rw [← hsum]; exact dvd_add hi hj)
        have hjlt : j.1 < m / 2 := by omega
        rw [hb j hjlt hjodd, mul_zero]
      · have hilt : i.1 < m / 2 := by omega
        rw [ha i hilt hi, zero_mul]
    · rfl

@[simp] lemma mem_twoStepFlagSubring {F : Type*} [CommRing F] {m : ℕ} {x : TruncPoly F m} :
    x ∈ twoStepFlagSubring F m ↔
      ∀ j : Fin m, j.1 < m / 2 → ¬ (2 ∣ j.1) → x.coeff j = 0 :=
  Iff.rfl

instance instDecidablePredTwoStepFlag {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ} :
    DecidablePred (· ∈ twoStepFlagSubring F m) :=
  fun x => show Decidable (∀ j : Fin m, j.1 < m / 2 → ¬ (2 ∣ j.1) → x.coeff j = 0) from
    inferInstance

/-- `twoStepFlagSubring F m` as an `F`-submodule (coordinate-mask form). -/
def twoStepFlagSubmodule (F : Type*) [CommRing F] (m : ℕ) : Submodule F (TruncPoly F m) :=
  coordSub (F := F) (fun j : Fin m => ¬ (j.1 < m / 2 ∧ ¬ (2 ∣ j.1)))

lemma mem_twoStepFlagSubmodule_iff {F : Type*} [CommRing F] {m : ℕ} {x : TruncPoly F m} :
    x ∈ twoStepFlagSubmodule F m ↔ x ∈ twoStepFlagSubring F m := by
  constructor
  · intro hx j hj hodd
    exact hx j (by push Not; exact ⟨hj, hodd⟩)
  · intro hx j h
    push Not at h
    exact hx j h.1 h.2

/-- Exact cardinality of the 2-step flag subring:
`|S_m| = q ^ ((m / 2 + 1) / 2 + (m - m / 2))`. -/
theorem twoStepFlagSubring_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    Fintype.card (twoStepFlagSubring F m) =
      (Fintype.card F) ^ ((m / 2 + 1) / 2 + (m - m / 2)) := by
  let P : Fin m → Prop := fun j => ¬ (j.1 < m / 2 ∧ ¬ (2 ∣ j.1))
  let e : twoStepFlagSubring F m ≃ coordSub (F := F) P :=
    { toFun := fun x => ⟨x.1, mem_twoStepFlagSubmodule_iff.mpr x.2⟩
      invFun := fun x => ⟨x.1, mem_twoStepFlagSubmodule_iff.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_coordSub]
  congr 1
  have hsplit :
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun j : Fin m => j.1 < m / 2 ∧ 2 ∣ j.1)).card +
        (Finset.univ.filter (fun j : Fin m => m / 2 ≤ j.1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, P]
      by_cases hlt : j.1 < m / 2
      · have hnotle : ¬ (m / 2 ≤ j.1) := by omega
        simp [hlt, hnotle, Nat.dvd_iff_mod_eq_zero]
      · have hle : m / 2 ≤ j.1 := by omega
        simp [hlt, hle]
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
  rw [hsplit]
  have hlow :
      (Finset.univ.filter (fun j : Fin m => j.1 < m / 2 ∧ 2 ∣ j.1)).card = (m / 2 + 1) / 2 := by
    rw [← card_even_lt (m / 2)]
    refine Finset.card_bij (fun (j : Fin m) hj => ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      refine ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.div_le_self m 2)⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2, (Finset.mem_filter.mp hk).2⟩
  have hhigh :
      (Finset.univ.filter (fun j : Fin m => m / 2 ≤ j.1)).card = m - m / 2 := by
    rw [← Fintype.card_fin (m - m / 2)]
    refine Finset.card_bij (fun (j : Fin m) hj => ⟨j.1 - m / 2, by
      have hge := (Finset.mem_filter.mp hj).2
      omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hv : j₁.1 - m / 2 = j₂.1 - m / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨m / 2 + k.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩, ?_⟩
      ext
      dsimp
      omega
  rw [hlow, hhigh]

/-- **Theorem 1.2 (Uniform `1/2`-Frostman at every scale for `twoStepFlagSubring`)**:
For every scale `1 ≤ k ≤ m`, `|π_k(S_m)|^2 ≥ q^k`. -/
theorem twoStepFlagSubring_allScale_half_frostman
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m k : ℕ)
    (_hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ((Finset.univ.filter (· ∈ twoStepFlagSubring F m)).image
      (projTrunc (K := F) hkm)).card ^ 2 ≥ (Fintype.card F) ^ k := by
  let emb : coordSub (F := F) (fun j : Fin k => 2 ∣ j.1) → TruncPoly F k := fun y => y.1
  let img := (Finset.univ.filter (· ∈ twoStepFlagSubring F m)).image (projTrunc (K := F) hkm)
  have hsub :
      ∀ y : coordSub (F := F) (fun j : Fin k => 2 ∣ j.1), emb y ∈ img := by
    intro y
    rw [Finset.mem_image]
    let x : TruncPoly F m :=
      ⟨fun j => if h : j.1 < k then y.1.coeff ⟨j.1, h⟩ else 0⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j _ hodd => ?_⟩
      dsimp [x]
      split_ifs with hjk
      · exact y.2 ⟨j.1, hjk⟩ hodd
      · rfl
    · ext j
      have hjk : j.1 < k := j.2
      simp [x, hjk, emb]
  have hcard_ge :
      Fintype.card (coordSub (F := F) (fun j : Fin k => 2 ∣ j.1)) ≤ img.card := by
    have hinj : Function.Injective (fun y : coordSub (F := F) (fun j : Fin k => 2 ∣ j.1) =>
        (⟨emb y, hsub y⟩ : img)) :=
      fun _ _ h => Subtype.ext (congrArg (fun z : img => z.1) h)
    have hle := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe] using hle
  rw [card_coordSub, card_even_lt] at hcard_ge
  have hexp : k ≤ 2 * ((k + 1) / 2) := by omega
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  calc
    (Fintype.card F) ^ k ≤ (Fintype.card F) ^ (2 * ((k + 1) / 2)) :=
      Nat.pow_le_pow_right hq hexp
    _ = ((Fintype.card F) ^ ((k + 1) / 2)) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ img.card ^ 2 := Nat.pow_le_pow_left hcard_ge 2

end TwoStepFlag

section NonIdealFlag

/-- **Theorem 1.2 (Non-ideal flag failure of multiplicative closure)**:
In `TruncPoly F 10`, the additive subspace `F[[t^4]] + t F[[t^2]]` contains `t`,
but does NOT contain `t * t = t^2`. -/
theorem nonIdealFlag_not_closed_mul (F : Type*) [Field F] :
    let V : Submodule F (TruncPoly F 10) :=
      sharpSubring (F := F) (m := 10) 4 ⊔
        mulSub (tVar F 10) (sharpSubring (F := F) (m := 10) 2)
    tVar F 10 ∈ V ∧ tVar F 10 * tVar F 10 ∉ V := by
  intro V
  constructor
  · refine Submodule.mem_sup_right ⟨1, one_mem_sharpSubring 2, ?_⟩
    exact mul_one (tVar F 10)
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, ⟨c, hc, rfl⟩, heq⟩
    change a + tVar F 10 * c = tVar F 10 * tVar F 10 at heq
    have h2 : (tVar F 10 * tVar F 10).coeff ⟨2, by omega⟩ = 1 := by
      rw [tVar_mul_coeff]
      simp
    have ha2 : a.coeff ⟨2, by omega⟩ = 0 := ha ⟨2, by omega⟩ (by decide)
    have htc2 : (tVar F 10 * c).coeff ⟨2, by omega⟩ = 0 := by
      rw [tVar_mul_coeff]
      simp only [show (1 : ℕ) ≤ 2 by omega, ↓reduceDIte]
      exact hc ⟨1, by omega⟩ (by decide)
    have hzero : (a + tVar F 10 * c).coeff ⟨2, by omega⟩ = 0 := by
      rw [TruncPoly.add_coeff, ha2, htc2, add_zero]
    have h10 : (1 : F) = 0 := by
      rw [← h2, ← heq, hzero]
    exact one_ne_zero h10

end NonIdealFlag

section SquareZeroAndNilpotent

/-- The constant-scalar `F`-submodule `F · 1 ⊆ TruncPoly F m`. -/
def constSub (F : Type*) [CommRing F] (m : ℕ) : Submodule F (TruncPoly F m) :=
  coordSub (F := F) (fun j : Fin m => j.1 = 0)

lemma C_mem_constSub {F : Type*} [CommRing F] {m : ℕ} (c : F) :
    TruncPoly.C (m := m) c ∈ constSub F m := by
  intro j hj
  simp [hj]

lemma exists_C_of_mem_constSub {F : Type*} [CommRing F] {m : ℕ}
    {x : TruncPoly F m} (hx : x ∈ constSub F m) :
    ∃ c : F, x = TruncPoly.C (m := m) c := by
  by_cases hm : 0 < m
  · refine ⟨x.coeff ⟨0, hm⟩, ?_⟩
    ext j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
      simp [hj0]
    · simp [hj, hx j hj]
  · refine ⟨0, ?_⟩
    ext j
    exact absurd j.2 (by omega)

lemma squareZero_mul_mem {F : Type*} [CommRing F] {m a : ℕ}
    (W : Submodule F (TruncPoly F m)) (hW : W ≤ filtIdeal (K := F) a)
    {x y : TruncPoly F m}
    (hx : x ∈ (constSub F m ⊔ W ⊔ filtIdeal (K := F) (2 * a) : Submodule F (TruncPoly F m)))
    (hy : y ∈ (constSub F m ⊔ W ⊔ filtIdeal (K := F) (2 * a) : Submodule F (TruncPoly F m))) :
    x * y ∈ (constSub F m ⊔ W ⊔ filtIdeal (K := F) (2 * a) : Submodule F (TruncPoly F m)) := by
  set U : Submodule F (TruncPoly F m) := constSub F m ⊔ W ⊔ filtIdeal (K := F) (2 * a)
  rcases Submodule.mem_sup.mp hx with ⟨cw₁, hcw₁, z₁, hz₁, rfl⟩
  rcases Submodule.mem_sup.mp hcw₁ with ⟨c₁, hc₁, w₁, hw₁, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨cw₂, hcw₂, z₂, hz₂, rfl⟩
  rcases Submodule.mem_sup.mp hcw₂ with ⟨c₂, hc₂, w₂, hw₂, rfl⟩
  rcases exists_C_of_mem_constSub hc₁ with ⟨α₁, rfl⟩
  rcases exists_C_of_mem_constSub hc₂ with ⟨α₂, rfl⟩
  have h1 : TruncPoly.C (m := m) α₁ * w₂ = α₁ • w₂ := (Algebra.smul_def α₁ w₂).symm
  have h2 : w₁ * TruncPoly.C (m := m) α₂ = α₂ • w₁ := by
    rw [mul_comm]
    exact (Algebra.smul_def α₂ w₁).symm
  have hC : TruncPoly.C (m := m) α₁ * TruncPoly.C (m := m) α₂ =
      TruncPoly.C (m := m) (α₁ * α₂) :=
    (map_mul (TruncPoly.C (m := m)) α₁ α₂).symm
  have hsplit :
      (TruncPoly.C (m := m) α₁ + w₁ + z₁) * (TruncPoly.C (m := m) α₂ + w₂ + z₂) =
        TruncPoly.C (m := m) (α₁ * α₂) + (α₁ • w₂ + α₂ • w₁) +
          (w₁ * w₂ + (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ +
            z₁ * (TruncPoly.C (m := m) α₂ + w₂)) := by
    calc
      (TruncPoly.C (m := m) α₁ + w₁ + z₁) * (TruncPoly.C (m := m) α₂ + w₂ + z₂)
          = (TruncPoly.C (m := m) α₁ + w₁ + z₁) * (TruncPoly.C (m := m) α₂ + w₂) +
              (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ := by rw [mul_add]
      _ = (TruncPoly.C (m := m) α₁ + w₁) * (TruncPoly.C (m := m) α₂ + w₂) +
            z₁ * (TruncPoly.C (m := m) α₂ + w₂) +
            (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ := by rw [add_mul]
      _ = (TruncPoly.C (m := m) α₁ * TruncPoly.C (m := m) α₂ + TruncPoly.C (m := m) α₁ * w₂ +
            (w₁ * TruncPoly.C (m := m) α₂ + w₁ * w₂)) +
            z₁ * (TruncPoly.C (m := m) α₂ + w₂) +
            (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ := by rw [add_mul, mul_add, mul_add]
      _ = TruncPoly.C (m := m) (α₁ * α₂) + (α₁ • w₂ + α₂ • w₁) +
            (w₁ * w₂ + (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ +
              z₁ * (TruncPoly.C (m := m) α₂ + w₂)) := by
            rw [hC, h1, h2]
            abel
  rw [hsplit]
  have hmem_const : TruncPoly.C (m := m) (α₁ * α₂) ∈ U :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (C_mem_constSub (α₁ * α₂)))
  have hmem_W : α₁ • w₂ + α₂ • w₁ ∈ U :=
    Submodule.mem_sup_left (Submodule.mem_sup_right
      (W.add_mem (W.smul_mem α₁ hw₂) (W.smul_mem α₂ hw₁)))
  have hww : w₁ * w₂ ∈ (filtIdeal (K := F) (2 * a) : Submodule F (TruncPoly F m)) := by
    have h2a : a + a = 2 * a := by omega
    rw [← h2a]
    exact mul_mem_filtIdeal_mul (hW hw₁) (hW hw₂)
  have hz2' : (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ ∈
      (filtIdeal (K := F) (2 * a) : Submodule F (TruncPoly F m)) :=
    mul_mem_filtIdeal_right (TruncPoly.C (m := m) α₁ + w₁ + z₁) hz₂
  have hz1' : z₁ * (TruncPoly.C (m := m) α₂ + w₂) ∈
      (filtIdeal (K := F) (2 * a) : Submodule F (TruncPoly F m)) := by
    rw [mul_comm z₁]
    exact mul_mem_filtIdeal_right (TruncPoly.C (m := m) α₂ + w₂) hz₁
  have hmem_filt :
      w₁ * w₂ + (TruncPoly.C (m := m) α₁ + w₁ + z₁) * z₂ +
        z₁ * (TruncPoly.C (m := m) α₂ + w₂) ∈ U :=
    Submodule.mem_sup_right
      ((filtIdeal (K := F) (2 * a)).add_mem
        ((filtIdeal (K := F) (2 * a)).add_mem hww hz2') hz1')
  exact U.add_mem (U.add_mem hmem_const hmem_W) hmem_filt

/-- **Theorem 1.2 (Square-zero arbitrary subspace subring)**:
For any `1 ≤ a`, `2 * a ≤ m`, and any `F`-submodule `W ≤ filtIdeal a`, the `F`-submodule
`F + W + t^{2a} R_m` is an exact unital `Subring (TruncPoly F m)`. -/
def squareZeroSubring {F : Type*} [CommRing F] {m a : ℕ}
    (W : Submodule F (TruncPoly F m))
    (hW : W ≤ filtIdeal (K := F) a) : Subring (TruncPoly F m) where
  toAddSubgroup := (constSub F m ⊔ W ⊔ filtIdeal (K := F) (2 * a)).toAddSubgroup
  one_mem' := Submodule.mem_sup_left (Submodule.mem_sup_left (C_mem_constSub 1))
  mul_mem' hx hy := squareZero_mul_mem W hW hx hy

theorem squareZeroSubring_isSubring {F : Type*} [CommRing F] {m a : ℕ}
    (_ha : 1 ≤ a) (_h2a : 2 * a ≤ m)
    (W : Submodule F (TruncPoly F m)) (hW : W ≤ filtIdeal (K := F) a) :
    ∃ R : Subring (TruncPoly F m),
      R.toAddSubgroup = (constSub F m ⊔ W ⊔ filtIdeal (K := F) (2 * a)).toAddSubgroup :=
  ⟨squareZeroSubring W hW, rfl⟩

/-- The nilpotent-tail subring `S_{m,a} = F + t^a R_m` as a `Subring (TruncPoly F m)`. -/
def nilpotentSubring (F : Type*) [CommRing F] (m a : ℕ) : Subring (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, 0 < j.1 → j.1 < a → x.coeff j = 0}
  add_mem' ha hb j h0 hlt := by simp [ha j h0 hlt, hb j h0 hlt]
  zero_mem' _ _ _ := rfl
  neg_mem' ha j h0 hlt := by simp [ha j h0 hlt]
  one_mem' j h0 _ := by simp [Nat.ne_of_gt h0]
  mul_mem' {x y} hx hy k h0 hlt := by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hsum
    · by_cases hi0 : i.1 = 0
      · have hj0 : 0 < j.1 := by omega
        have hjlt : j.1 < a := by omega
        rw [hy j hj0 hjlt, mul_zero]
      · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hilt : i.1 < a := by omega
        rw [hx i hi_pos hilt, zero_mul]
    · rfl

@[simp] lemma mem_nilpotentSubring {F : Type*} [CommRing F] {m a : ℕ} {x : TruncPoly F m} :
    x ∈ nilpotentSubring F m a ↔ ∀ j : Fin m, 0 < j.1 → j.1 < a → x.coeff j = 0 :=
  Iff.rfl

instance instDecidablePredNilpotentSubring {F : Type*} [CommRing F] [DecidableEq F] {m a : ℕ} :
    DecidablePred (· ∈ nilpotentSubring F m a) :=
  fun x => show Decidable (∀ j : Fin m, 0 < j.1 → j.1 < a → x.coeff j = 0) from inferInstance

/-- **Theorem 1.2 (Nilpotent subring non-doubling cardinality)**:
For `m ≥ 6`, `a = m / 3`, and `S_m = F + t^a R_m`, the pointwise sumset satisfies
`|S_m + t * S_m| = |F| * |S_m|`. -/
theorem nilpotent_subring_non_doubling_card
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (hm : 6 ≤ m) :
    let a := m / 3
    let S : Finset (TruncPoly F m) := Finset.univ.filter (· ∈ nilpotentSubring F m a)
    (S + S.image (fun x => tVar F m * x)).card = Fintype.card F * S.card := by
  intro a S
  have ha2 : 2 ≤ a := by omega
  have ham : a < m := by omega
  let P₀ : Fin m → Prop := fun j => j.1 = 0 ∨ a ≤ j.1
  let P₁ : Fin m → Prop := fun j => j.1 = 0 ∨ j.1 = 1 ∨ a ≤ j.1
  have hS_eq : S = Finset.univ.filter (· ∈ coordSub (F := F) P₀) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_nilpotentSubring, coordSub,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, P₀]
    constructor
    · intro hx j hj
      push Not at hj
      exact hx j (Nat.pos_of_ne_zero hj.1) hj.2
    · intro hx j h0 hlt
      exact hx j (by push Not; exact ⟨Nat.ne_of_gt h0, hlt⟩)
  have hSum_eq :
      S + S.image (fun x => tVar F m * x) = Finset.univ.filter (· ∈ coordSub (F := F) P₁) := by
    ext y
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
      rw [Finset.mem_filter] at hx₁ hx₂
      intro j hj
      simp only [P₁, not_or, not_le] at hj
      rw [TruncPoly.add_coeff, hx₁.2 j (by omega) hj.2.2, zero_add, tVar_mul_coeff]
      have hj1 : 1 ≤ j.1 := by omega
      simp only [hj1, ↓reduceDIte]
      exact hx₂.2 ⟨j.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro hy
      let c : F := y.coeff ⟨1, by omega⟩
      let x₂ : TruncPoly F m := TruncPoly.C c
      let x₁ : TruncPoly F m := y - tVar F m * x₂
      have hx₂ : x₂ ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j h0 _ => ?_⟩
        simp [x₂, Nat.ne_of_gt h0]
      have hx₁ : x₁ ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j h0 hlt => ?_⟩
        simp only [x₁, TruncPoly.sub_coeff, tVar_mul_coeff]
        have hj1 : 1 ≤ j.1 := h0
        simp only [hj1, ↓reduceDIte]
        by_cases hj_eq1 : j.1 = 1
        · have hjfin : j = ⟨1, by omega⟩ := Fin.ext hj_eq1
          simp [x₂, c, hjfin]
        · have hnotP₁ : ¬ P₁ j := by
            simp only [P₁, not_or, not_le]
            exact ⟨Nat.ne_of_gt h0, hj_eq1, hlt⟩
          have hyj : y.coeff j = 0 := hy j hnotP₁
          have hsub : j.1 - 1 ≠ 0 := by omega
          simp [x₂, hyj, hsub]
      exact ⟨x₁, hx₁, tVar F m * x₂, ⟨x₂, hx₂, rfl⟩, sub_add_cancel y _⟩
  rw [hSum_eq, hS_eq]
  have hcard₀ :
      (Finset.univ.filter (· ∈ coordSub (F := F) P₀)).card =
        (Fintype.card F) ^ (Finset.univ.filter P₀).card := by
    rw [← Fintype.card_subtype, card_coordSub]
  have hcard₁ :
      (Finset.univ.filter (· ∈ coordSub (F := F) P₁)).card =
        (Fintype.card F) ^ (Finset.univ.filter P₁).card := by
    rw [← Fintype.card_subtype, card_coordSub]
  rw [hcard₀, hcard₁]
  have hidx : (Finset.univ.filter P₁).card = (Finset.univ.filter P₀).card + 1 := by
    have hinsert :
        Finset.univ.filter P₁ = insert (⟨1, by omega⟩ : Fin m) (Finset.univ.filter P₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, P₀, P₁]
      constructor
      · rintro (h0 | h1 | ha)
        · exact Or.inr (Or.inl h0)
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inr ha)
      · rintro (rfl | h0 | ha)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h0
        · exact Or.inr (Or.inr ha)
    have hnotmem : (⟨1, by omega⟩ : Fin m) ∉ Finset.univ.filter P₀ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₀, not_or, not_le]
      exact ⟨by omega, by omega⟩
    rw [hinsert, Finset.card_insert_of_notMem hnotmem]
  rw [hidx, pow_succ, mul_comm]

end SquareZeroAndNilpotent

section StabilizerCollapse

/-- The even-power subring `F[[t^2]]/(t^m)` viewed as a `ZMod p`-submodule of `TruncPoly F m`. -/
def evenSubZp (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] (m : ℕ) :
    Submodule (ZMod p) (TruncPoly F m) where
  carrier := {x : TruncPoly F m | ∀ j : Fin m, ¬ (2 ∣ j.1) → x.coeff j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c a ha j hj := by simp [ha j hj]

/-- The PFR-perturbed half-dimensional additive subgroup `H_m = F[[t^2]]/(t^m) ⊔ (ZMod p) ∙ t`. -/
def pfrHalfSubmodule (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] (m : ℕ) :
    Submodule (ZMod p) (TruncPoly F m) :=
  evenSubZp p F m ⊔ Submodule.span (ZMod p) {tVar F m}

/-- The exact multiplicative stabilizer `{b | ∀ x ∈ H, b * x ∈ H}` of a `ZMod p`-submodule `H`,
which is always a unital `Subring (TruncPoly F m)`. -/
def mulStabilizer {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {m : ℕ}
    (H : Submodule (ZMod p) (TruncPoly F m)) : Subring (TruncPoly F m) where
  carrier := {b : TruncPoly F m | ∀ x ∈ H, b * x ∈ H}
  add_mem' ha hb x hx := by
    rw [add_mul]
    exact H.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by
    rw [zero_mul]
    exact H.zero_mem
  neg_mem' ha x hx := by
    rw [neg_mul]
    exact H.neg_mem (ha x hx)
  one_mem' x hx := by
    rw [one_mul]
    exact hx
  mul_mem' ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)

@[simp] lemma mem_mulStabilizer {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} {H : Submodule (ZMod p) (TruncPoly F m)} {b : TruncPoly F m} :
    b ∈ mulStabilizer H ↔ ∀ x ∈ H, b * x ∈ H :=
  Iff.rfl

lemma mem_pfrHalfSubmodule_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} {x : TruncPoly F m} :
    x ∈ pfrHalfSubmodule p F m ↔
      (∀ j : Fin m, ¬ (2 ∣ j.1) → j.1 ≠ 1 → x.coeff j = 0) ∧
      (∀ h1 : 1 < m, ∃ c : ZMod p, algebraMap (ZMod p) F c = x.coeff ⟨1, h1⟩) := by
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    refine ⟨fun j hodd hj1 => ?_, fun h1 => ⟨c, ?_⟩⟩
    · rw [TruncPoly.add_coeff, ha j hodd, zero_add, TruncPoly.smul_coeff, tVar_coeff]
      simp [hj1]
    · rw [TruncPoly.add_coeff, ha ⟨1, h1⟩ (by dsimp; omega), zero_add, TruncPoly.smul_coeff,
        tVar_coeff]
      simp [Algebra.smul_def]
  · rintro ⟨hodd, h1⟩
    by_cases hm1 : 1 < m
    · rcases h1 hm1 with ⟨c, hc⟩
      have ha : x - c • tVar F m ∈ evenSubZp p F m := by
        intro j hjodd
        rw [TruncPoly.sub_coeff, TruncPoly.smul_coeff, tVar_coeff]
        by_cases hj1 : j.1 = 1
        · have hjfin : j = ⟨1, hm1⟩ := Fin.ext hj1
          rw [hjfin]
          simp [Algebra.smul_def, hc]
        · rw [hodd j hjodd hj1]
          simp [hj1]
      have hdecomp : (x - c • tVar F m) + c • tVar F m = x := sub_add_cancel x _
      rw [← hdecomp]
      exact Submodule.add_mem_sup ha (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    · have ha : x ∈ evenSubZp p F m := by
        intro j hjodd
        have hj0 : j.1 = 0 := by have := j.2; omega
        exact absurd (by rw [hj0]; exact dvd_zero 2) hjodd
      exact Submodule.mem_sup_left ha

instance instDecidablePredPfrHalf {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [DecidableEq F] [Algebra (ZMod p) F] {m : ℕ} :
    DecidablePred (· ∈ pfrHalfSubmodule p F m) :=
  fun _ => decidable_of_iff _ mem_pfrHalfSubmodule_iff.symm

instance instDecidablePredMulStabPfrHalf {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] {m : ℕ} :
    DecidablePred (· ∈ mulStabilizer (pfrHalfSubmodule p F m)) :=
  fun b => show Decidable (∀ x : TruncPoly F m, x ∈ pfrHalfSubmodule p F m →
    b * x ∈ pfrHalfSubmodule p F m) from inferInstance

private lemma one_mem_pfrHalf {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} :
    (1 : TruncPoly F m) ∈ pfrHalfSubmodule p F m :=
  Submodule.mem_sup_left (one_mem_sharpSubring 2)

private lemma tVar_mem_pfrHalf {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} :
    tVar F m ∈ pfrHalfSubmodule p F m :=
  Submodule.mem_sup_right (Submodule.subset_span rfl)

private lemma C_mem_pfrHalf {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (α : F) :
    TruncPoly.C (m := m) α ∈ pfrHalfSubmodule p F m := by
  refine Submodule.mem_sup_left (fun j hodd => ?_)
  have hj0 : j.1 ≠ 0 := fun h0 => hodd (by rw [h0]; exact dvd_zero 2)
  simp [hj0]

private lemma mulStab_pfrHalf_coeff0_mem_range {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 2 ≤ m) {b : TruncPoly F m}
    (hb : b ∈ mulStabilizer (pfrHalfSubmodule p F m)) :
    ∃ c : ZMod p, algebraMap (ZMod p) F c = b.coeff ⟨0, by omega⟩ := by
  have hbt : b * tVar F m ∈ pfrHalfSubmodule p F m := hb _ tVar_mem_pfrHalf
  rcases (mem_pfrHalfSubmodule_iff.mp hbt).2 (by omega) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hc, mul_comm, tVar_mul_coeff]
  simp

private lemma mulStab_pfrHalf_even_zero_of_succ_lt {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} {b : TruncPoly F m}
    (hb : b ∈ mulStabilizer (pfrHalfSubmodule p F m))
    (j : Fin m) (hj2 : 2 ≤ j.1) (hjeven : 2 ∣ j.1) (hsucc : j.1 + 1 < m) :
    b.coeff j = 0 := by
  have hbt : b * tVar F m ∈ pfrHalfSubmodule p F m := hb _ tVar_mem_pfrHalf
  have hodd : ¬ (2 ∣ (j.1 + 1)) := by
    rcases hjeven with ⟨k, hk⟩
    omega
  have hcoef := (mem_pfrHalfSubmodule_iff.mp hbt).1 ⟨j.1 + 1, hsucc⟩ hodd (by dsimp; omega)
  rw [mul_comm, tVar_mul_coeff] at hcoef
  have h1 : 1 ≤ j.1 + 1 := by omega
  simpa [h1] using hcoef

private lemma mulStab_pfrHalf_coeff1_zero_of_ge4 {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : 4 ≤ m) {b : TruncPoly F m}
    (hb : b ∈ mulStabilizer (pfrHalfSubmodule p F m)) :
    b.coeff ⟨1, by omega⟩ = 0 := by
  have ht2 : monomial (F := F) m 2 ∈ pfrHalfSubmodule p F m := by
    refine Submodule.mem_sup_left (fun j hodd => ?_)
    have hj2 : j.1 ≠ 2 := fun h => hodd (by rw [h])
    simp [hj2]
  have hbt2 : b * monomial (F := F) m 2 ∈ pfrHalfSubmodule p F m := hb _ ht2
  have hcoef := (mem_pfrHalfSubmodule_iff.mp hbt2).1 ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  rw [mul_comm, monomial_mul_coeff] at hcoef
  simpa using hcoef

private lemma mulStab_pfrHalf_coeff1_zero_of_finrank_ge2 {p : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : 2 ≤ m)
    (hf : 2 ≤ Module.finrank (ZMod p) F) {b : TruncPoly F m}
    (hb : b ∈ mulStabilizer (pfrHalfSubmodule p F m)) :
    b.coeff ⟨1, by omega⟩ = 0 := by
  by_contra hne
  let L : Submodule (ZMod p) F := Submodule.span (ZMod p) {(1 : F)}
  have hL_lt : L ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank (ZMod p) L ≤ 1 := by
      have hcard := finrank_span_le_card (R := ZMod p) ({(1 : F)} : Set F)
      simpa [L] using hcard
    rw [htop, finrank_top] at h1
    omega
  have hex : ∃ β : F, β ∉ L := by
    by_contra hall
    push Not at hall
    exact hL_lt (eq_top_iff.mpr fun β _ => hall β)
  rcases hex with ⟨β, hβ⟩
  let α : F := β * (b.coeff ⟨1, by omega⟩)⁻¹
  have hba : b * TruncPoly.C α ∈ pfrHalfSubmodule p F m := hb _ (C_mem_pfrHalf α)
  rcases (mem_pfrHalfSubmodule_iff.mp hba).2 (by omega) with ⟨c, hc⟩
  rw [mul_comm, TruncPoly.C_mul_coeff] at hc
  have hβeq : algebraMap (ZMod p) F c = β := by
    rw [hc]
    simp [α, mul_assoc, inv_mul_cancel₀ hne]
  apply hβ
  rw [← hβeq]
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  rw [Algebra.smul_def, mul_one]

/-- **Theorem 1.2 (Stabilizer collapse, Case 1: `m = 3, f = 1`)**:
Over the prime field (`finrank = 1`), `H_3 = R_3` so `|Stab(H_3)| = p^3`. -/
theorem stabilizer_collapse_m3_prime
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (hf : Module.finrank (ZMod p) F = 1) :
    Fintype.card (mulStabilizer (pfrHalfSubmodule p F 3)) = p ^ 3 := by
  have hcardF : Fintype.card F = p := by
    let b := Module.finBasis (ZMod p) F
    have hcard := Fintype.card_congr b.equivFun.toEquiv
    rw [Fintype.card_fun, Fintype.card_fin, hf, pow_one, ZMod.card] at hcard
    exact hcard
  have hsurj : Function.Surjective (algebraMap (ZMod p) F) := by
    have hinj : Function.Injective (algebraMap (ZMod p) F) :=
      RingHom.injective (algebraMap (ZMod p) F)
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hcardF]⟩ |>.2
  have htop : mulStabilizer (pfrHalfSubmodule p F 3) = ⊤ := by
    ext b
    simp only [Subring.mem_top, iff_true, mem_mulStabilizer]
    intro x _
    rw [mem_pfrHalfSubmodule_iff]
    refine ⟨fun j hodd hj1 => ?_, fun _ => hsurj _⟩
    have hj : j.1 < 3 := j.2
    omega
  let e : mulStabilizer (pfrHalfSubmodule p F 3) ≃ TruncPoly F 3 :=
    { toFun := Subtype.val
      invFun := fun b => ⟨b, by rw [htop]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, TruncPoly.card_truncPoly, hcardF]

/-- **Theorem 1.2 (Stabilizer collapse, Case 2: `m = 3, f ≥ 2`)**:
Over any proper extension `F / F_p` (`f ≥ 2`), `Stab(H_3) = F_p + F · t^2` has size `p * q`. -/
theorem stabilizer_collapse_m3_ext
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (hf : 2 ≤ Module.finrank (ZMod p) F) :
    Fintype.card (mulStabilizer (pfrHalfSubmodule p F 3)) = p * Fintype.card F := by
  let mkB : ZMod p × F → TruncPoly F 3 := fun z =>
    TruncPoly.C (algebraMap (ZMod p) F z.1) + z.2 • monomial (F := F) 3 2
  have hmem : ∀ z : ZMod p × F, mkB z ∈ mulStabilizer (pfrHalfSubmodule p F 3) := by
    intro z x hx
    rw [mem_pfrHalfSubmodule_iff]
    refine ⟨fun j hodd hj1 => ?_, fun _ => ?_⟩
    · have hj : j.1 < 3 := j.2
      omega
    · rcases (mem_pfrHalfSubmodule_iff.mp hx).2 (by omega) with ⟨cx, hcx⟩
      refine ⟨z.1 * cx, ?_⟩
      change algebraMap (ZMod p) F (z.1 * cx) =
        ((TruncPoly.C (algebraMap (ZMod p) F z.1) + z.2 • monomial (F := F) 3 2) * x).coeff ⟨1, by omega⟩
      rw [add_mul, TruncPoly.add_coeff, TruncPoly.C_mul_coeff, smul_mul_assoc,
        TruncPoly.smul_coeff, monomial_mul_coeff]
      simp [map_mul, hcx]
  have hchar : ∀ b ∈ mulStabilizer (pfrHalfSubmodule p F 3), ∃ z : ZMod p × F, mkB z = b := by
    intro b hb
    rcases mulStab_pfrHalf_coeff0_mem_range (by omega) hb with ⟨c, hc⟩
    have hb1 : b.coeff ⟨1, by omega⟩ = 0 :=
      mulStab_pfrHalf_coeff1_zero_of_finrank_ge2 (by omega) hf hb
    refine ⟨(c, b.coeff ⟨2, by omega⟩), ?_⟩
    ext j
    have hj : j.1 < 3 := j.2
    interval_cases h : j.1
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h
      rw [hj0]
      simp [mkB, hc]
    · have hj1 : j = ⟨1, by omega⟩ := Fin.ext h
      rw [hj1, hb1]
      simp [mkB]
    · have hj2 : j = ⟨2, by omega⟩ := Fin.ext h
      rw [hj2]
      simp [mkB]
  let φ : ZMod p × F → mulStabilizer (pfrHalfSubmodule p F 3) := fun z => ⟨mkB z, hmem z⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro z₁ z₂ h
      have heq : mkB z₁ = mkB z₂ := congrArg Subtype.val h
      have h0 := congrArg (fun u : TruncPoly F 3 => u.coeff ⟨0, by omega⟩) heq
      have h2 := congrArg (fun u : TruncPoly F 3 => u.coeff ⟨2, by omega⟩) heq
      simp only [mkB, TruncPoly.add_coeff, TruncPoly.C_coeff, TruncPoly.smul_coeff,
        monomial_coeff, smul_eq_mul] at h0 h2
      have hc : z₁.1 = z₂.1 := RingHom.injective (algebraMap (ZMod p) F) (by simpa using h0)
      have hα : z₁.2 = z₂.2 := by simpa using h2
      exact Prod.ext hc hα
    · rintro ⟨b, hb⟩
      rcases hchar b hb with ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, ZMod.card]

/-- **Theorem 1.2 (Stabilizer collapse, Case 3: `Even m, m ≥ 4`)**:
For every even `m ≥ 4`, the exact multiplicative stabilizer of `H_m` collapses completely to
the prime field `F_p`: `|Stab(H_m)| = p`. -/
theorem stabilizer_collapse_even
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {m : ℕ} (heven : Even m) (hm : 4 ≤ m) :
    Fintype.card (mulStabilizer (pfrHalfSubmodule p F m)) = p := by
  let mkB : ZMod p → TruncPoly F m := fun c => TruncPoly.C (algebraMap (ZMod p) F c)
  have hmem : ∀ c : ZMod p, mkB c ∈ mulStabilizer (pfrHalfSubmodule p F m) := by
    intro c x hx
    have hsmul : mkB c * x = c • x := (Algebra.smul_def c x).symm
    rw [hsmul]
    exact (pfrHalfSubmodule p F m).smul_mem c hx
  let φ : ZMod p → mulStabilizer (pfrHalfSubmodule p F m) := fun c => ⟨mkB c, hmem c⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      have heq := congrArg (fun u : mulStabilizer (pfrHalfSubmodule p F m) =>
        u.1.coeff ⟨0, by omega⟩) h
      simp only [φ, mkB, TruncPoly.C_coeff, ↓reduceIte] at heq
      exact RingHom.injective (algebraMap (ZMod p) F) heq
    · rintro ⟨b, hb⟩
      rcases mulStab_pfrHalf_coeff0_mem_range (by omega) hb with ⟨c, hc⟩
      have hb_in : b ∈ pfrHalfSubmodule p F m := by
        simpa using hb 1 one_mem_pfrHalf
      have hb1 : b.coeff ⟨1, by omega⟩ = 0 := mulStab_pfrHalf_coeff1_zero_of_ge4 hm hb
      refine ⟨c, Subtype.ext ?_⟩
      ext j
      by_cases hj0 : j.1 = 0
      · have hjfin : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjfin]
        simp [φ, mkB, hc]
      · simp only [φ, mkB, TruncPoly.C_coeff, hj0, ↓reduceIte]
        by_cases hj1 : j.1 = 1
        · have hjfin : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hjfin, hb1]
        · by_cases hje : 2 ∣ j.1
          · rcases heven with ⟨r, hr⟩
            rcases hje with ⟨k, hk⟩
            have hsucc : j.1 + 1 < m := by have := j.2; omega
            exact (mulStab_pfrHalf_even_zero_of_succ_lt hb j (by omega) ⟨k, hk⟩ hsucc).symm
          · exact ((mem_pfrHalfSubmodule_iff.mp hb_in).1 j hje hj1).symm
  rw [← Fintype.card_of_bijective hbij, ZMod.card]

/-- **Theorem 1.2 (Stabilizer collapse, Case 4: `Odd m, m ≥ 5`)**:
For every odd `m ≥ 5`, `Stab(H_m) = F_p + F · t^{m-1}` has cardinality `p * q`. -/
theorem stabilizer_collapse_odd
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m) :
    Fintype.card (mulStabilizer (pfrHalfSubmodule p F m)) = p * Fintype.card F := by
  let mkB : ZMod p × F → TruncPoly F m := fun z =>
    TruncPoly.C (algebraMap (ZMod p) F z.1) + z.2 • monomial (F := F) m (m - 1)
  have hm1_even : 2 ∣ (m - 1) := by
    rcases hodd with ⟨r, rfl⟩
    exact ⟨r, by omega⟩
  have hmem : ∀ z : ZMod p × F, mkB z ∈ mulStabilizer (pfrHalfSubmodule p F m) := by
    intro z x hx
    change (TruncPoly.C (algebraMap (ZMod p) F z.1) + z.2 • monomial (F := F) m (m - 1)) * x ∈
      pfrHalfSubmodule p F m
    rw [add_mul]
    refine (pfrHalfSubmodule p F m).add_mem ?_ ?_
    · have hsmul : TruncPoly.C (algebraMap (ZMod p) F z.1) * x = z.1 • x :=
        (Algebra.smul_def z.1 x).symm
      rw [hsmul]
      exact (pfrHalfSubmodule p F m).smul_mem z.1 hx
    · refine Submodule.mem_sup_left (fun j hjodd => ?_)
      rw [smul_mul_assoc, TruncPoly.smul_coeff, monomial_mul_coeff]
      have hlt : ¬ (m - 1 ≤ j.1) := by
        intro hge
        have hjeq : j.1 = m - 1 := by have := j.2; omega
        exact hjodd (by rw [hjeq]; exact hm1_even)
      simp [hlt]
  let φ : ZMod p × F → mulStabilizer (pfrHalfSubmodule p F m) := fun z => ⟨mkB z, hmem z⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro z₁ z₂ h
      have heq : mkB z₁ = mkB z₂ := congrArg Subtype.val h
      have h0 := congrArg (fun u : TruncPoly F m => u.coeff ⟨0, by omega⟩) heq
      have hlast := congrArg (fun u : TruncPoly F m => u.coeff ⟨m - 1, by omega⟩) heq
      have h0ne : (0 : ℕ) ≠ m - 1 := by omega
      have hlastne : m - 1 ≠ 0 := by omega
      simp only [mkB, TruncPoly.add_coeff, TruncPoly.C_coeff, TruncPoly.smul_coeff,
        monomial_coeff, smul_eq_mul, h0ne, hlastne, ↓reduceIte, mul_zero, add_zero, zero_add,
        mul_one] at h0 hlast
      exact Prod.ext (RingHom.injective (algebraMap (ZMod p) F) h0) hlast
    · rintro ⟨b, hb⟩
      rcases mulStab_pfrHalf_coeff0_mem_range (by omega) hb with ⟨c, hc⟩
      have hb_in : b ∈ pfrHalfSubmodule p F m := by
        simpa using hb 1 one_mem_pfrHalf
      have hb1 : b.coeff ⟨1, by omega⟩ = 0 := mulStab_pfrHalf_coeff1_zero_of_ge4 (by omega) hb
      refine ⟨(c, b.coeff ⟨m - 1, by omega⟩), Subtype.ext ?_⟩
      ext j
      by_cases hj0 : j.1 = 0
      · have hjfin : j = ⟨0, by omega⟩ := Fin.ext hj0
        have h0ne : (0 : ℕ) ≠ m - 1 := by omega
        rw [hjfin]
        simp [φ, mkB, hc, h0ne]
      · by_cases hjlast : j.1 = m - 1
        · have hjfin : j = ⟨m - 1, by omega⟩ := Fin.ext hjlast
          have hlastne : m - 1 ≠ 0 := by omega
          rw [hjfin]
          simp [φ, mkB, hlastne]
        · simp only [φ, mkB, TruncPoly.add_coeff, TruncPoly.C_coeff, TruncPoly.smul_coeff,
            monomial_coeff, smul_eq_mul, hj0, hjlast, ↓reduceIte, mul_zero, add_zero]
          by_cases hj1 : j.1 = 1
          · have hjfin : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hjfin, hb1]
          · by_cases hje : 2 ∣ j.1
            · have hsucc : j.1 + 1 < m := by have := j.2; omega
              exact (mulStab_pfrHalf_even_zero_of_succ_lt hb j (by omega) hje hsucc).symm
            · exact ((mem_pfrHalfSubmodule_iff.mp hb_in).1 j hje hj1).symm
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, ZMod.card]

/-- **Theorem 1.2 (Approximate `+1`-dimensional stabilizer contains the entire even subring)**:
For EVERY `x ∈ F[[t^2]]/(t^m)`, `dim_{F_p}(H_m ⊔ x H_m) - dim_{F_p}(H_m) ≤ 1`,
even though the exact stabilizer collapses to `F_p` for even `m ≥ 4`. -/
theorem approx_stabilizer_le_one_on_subring
    (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
    {m : ℕ} {x : TruncPoly F m} (hx : x ∈ evenSubring F m) :
    Module.finrank (ZMod p)
        (pfrHalfSubmodule p F m ⊔ mulSub x (pfrHalfSubmodule p F m) :
          Submodule (ZMod p) (TruncPoly F m)) -
      Module.finrank (ZMod p) (pfrHalfSubmodule p F m) ≤ 1 := by
  set H : Submodule (ZMod p) (TruncPoly F m) := pfrHalfSubmodule p F m
  set L : Submodule (ZMod p) (TruncPoly F m) := Submodule.span (ZMod p) {x * tVar F m}
  have hle : H ⊔ mulSub x H ≤ H ⊔ L := by
    apply sup_le le_sup_left
    rintro _ ⟨h, hh, rfl⟩
    rcases Submodule.mem_sup.mp hh with ⟨e, he, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    change x * (e + c • tVar F m) ∈ H ⊔ L
    rw [mul_add, mul_smul_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Submodule.mem_sup_left (mul_mem_sharpSubring 2 hx he)
    · exact Submodule.smul_mem L c (Submodule.subset_span rfl)
  have hmon : Module.finrank (ZMod p) (H ⊔ mulSub x H : Submodule (ZMod p) (TruncPoly F m)) ≤
      Module.finrank (ZMod p) (H ⊔ L : Submodule (ZMod p) (TruncPoly F m)) :=
    Submodule.finrank_mono hle
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq H L
  have hL : Module.finrank (ZMod p) L ≤ 1 := by
    have hcard := finrank_span_le_card (R := ZMod p) ({x * tVar F m} : Set (TruncPoly F m))
    simpa [L] using hcard
  omega

end StabilizerCollapse

section NonMonomialF2

/-- The non-monomial generator `g = t^2 + t^3` in `TruncPoly (ZMod 2) m`. -/
def nonmonomialGen (m : ℕ) : TruncPoly (ZMod 2) m :=
  monomial m 2 + monomial m 3

/-- The exact non-monomial subring `F_2[[t^2 + t^3]] / (t^m)` generated by `t^2 + t^3`. -/
def nonmonomialF2Subring (m : ℕ) : Subring (TruncPoly (ZMod 2) m) :=
  Subring.closure {nonmonomialGen m}

private lemma nonmonomialGen_coeff_lt (m : ℕ) (j : Fin m) (hj : j.1 < 2) :
    (nonmonomialGen m).coeff j = 0 := by
  have hj2 : j.1 ≠ 2 := by omega
  have hj3 : j.1 ≠ 3 := by omega
  simp [nonmonomialGen, hj2, hj3]

private lemma nonmonomialGen_coeff_two (m : ℕ) (h2 : 2 < m) :
    (nonmonomialGen m).coeff ⟨2, h2⟩ = 1 := by
  simp [nonmonomialGen]

private lemma nonmonomialGen_pow_coeff_lt (m k : ℕ) (j : Fin m) (hj : j.1 < 2 * k) :
    (nonmonomialGen m ^ k).coeff j = 0 := by
  induction k generalizing j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_lower_zero (s := 2 * k) (k := 2)
      (fun i hi => ih i hi)
      (fun i hi => nonmonomialGen_coeff_lt m i hi) j (by omega)

private lemma nonmonomialGen_pow_coeff_eq (m k : ℕ) (hk : 2 * k < m) :
    (nonmonomialGen m ^ k).coeff ⟨2 * k, hk⟩ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hlead := coeff_mul_lead_of_lower_zero
      (b := nonmonomialGen m ^ k) (x := nonmonomialGen m)
      (s := ⟨2 * k, by omega⟩) (k := ⟨2, by omega⟩)
      (fun i hi => nonmonomialGen_pow_coeff_lt m k i hi)
      (fun i hi => nonmonomialGen_coeff_lt m i hi)
      (by dsimp; omega)
    have heq : (⟨2 * k + 2, by omega⟩ : Fin m) = ⟨2 * (k + 1), hk⟩ := by
      ext; dsimp; omega
    rw [heq] at hlead
    rw [hlead, ih (by omega), nonmonomialGen_coeff_two m (by omega), mul_one]

private lemma nonmonomialGen_pow_eq_zero_of_ge (m k : ℕ) (hk : m ≤ 2 * k) :
    nonmonomialGen m ^ k = 0 := by
  ext j
  rw [nonmonomialGen_pow_coeff_lt m k j (lt_of_lt_of_le j.2 hk), TruncPoly.zero_coeff]

/-- Polynomial evaluation map `(Fin ((m + 1) / 2) → ZMod 2) → TruncPoly (ZMod 2) m`
sending `c ↦ ∑ k, c k • (t^2 + t^3)^k`. -/
def evalNonmonomialF2 (m : ℕ) (c : Fin ((m + 1) / 2) → ZMod 2) : TruncPoly (ZMod 2) m :=
  ∑ k : Fin ((m + 1) / 2), c k • nonmonomialGen m ^ k.1

private lemma evalNonmonomialF2_coeff (m : ℕ) (c : Fin ((m + 1) / 2) → ZMod 2) (j : Fin m) :
    (evalNonmonomialF2 m c).coeff j =
      ∑ k : Fin ((m + 1) / 2), c k * (nonmonomialGen m ^ k.1).coeff j := by
  unfold evalNonmonomialF2
  have hlin : (coeffLin (K := ZMod 2) j)
      (∑ k : Fin ((m + 1) / 2), c k • nonmonomialGen m ^ k.1) =
      ∑ k : Fin ((m + 1) / 2), c k • (nonmonomialGen m ^ k.1).coeff j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, coeffLin_apply]
  simp only [coeffLin_apply, smul_eq_mul] at hlin
  exact hlin

private lemma evalNonmonomialF2_even_val (m : ℕ) {c : Fin ((m + 1) / 2) → ZMod 2}
    (hc : c ≠ 0) :
    ∃ k : ℕ, ∃ hk : 2 * k < m,
      (∀ j : Fin m, j.1 < 2 * k → (evalNonmonomialF2 m c).coeff j = 0) ∧
      (evalNonmonomialF2 m c).coeff ⟨2 * k, hk⟩ ≠ 0 := by
  have hex : ∃ n : ℕ, ∃ h : n < (m + 1) / 2, c ⟨n, h⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc
    funext k
    exact hall k.1 k.2
  classical
  let k₀ := Nat.find hex
  obtain ⟨hk₀_lt, hk₀_ne⟩ := Nat.find_spec hex
  have hk₀_min : ∀ n : ℕ, n < k₀ → ∀ h : n < (m + 1) / 2, c ⟨n, h⟩ = 0 := by
    intro n hn h
    by_contra hne
    exact Nat.find_min hex hn ⟨h, hne⟩
  have h2k₀ : 2 * k₀ < m := by omega
  refine ⟨k₀, h2k₀, ?_, ?_⟩
  · intro j hj
    rw [evalNonmonomialF2_coeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < k₀
    · rw [hk₀_min k.1 hk k.2, zero_mul]
    · have hle : 2 * k₀ ≤ 2 * k.1 := by omega
      rw [nonmonomialGen_pow_coeff_lt m k.1 j (lt_of_lt_of_le hj hle), mul_zero]
  · rw [evalNonmonomialF2_coeff]
    let kfin : Fin ((m + 1) / 2) := ⟨k₀, hk₀_lt⟩
    rw [Finset.sum_eq_single kfin]
    · rw [nonmonomialGen_pow_coeff_eq m k₀ h2k₀, mul_one]
      exact hk₀_ne
    · intro k _ hne
      by_cases hk : k.1 < k₀
      · rw [hk₀_min k.1 hk k.2, zero_mul]
      · have hgt : k₀ < k.1 := lt_of_le_of_ne (not_lt.mp hk) (fun heq => hne (Fin.ext heq.symm))
        rw [nonmonomialGen_pow_coeff_lt m k.1 ⟨2 * k₀, h2k₀⟩ (by dsimp; omega), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ kfin) hmem

private lemma evalNonmonomialF2_injective (m : ℕ) :
    Function.Injective (evalNonmonomialF2 m) := by
  intro c₁ c₂ heq
  by_contra hne
  have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_zero : evalNonmonomialF2 m (c₁ - c₂) = 0 := by
    have hadd : evalNonmonomialF2 m (c₁ - c₂) = evalNonmonomialF2 m c₁ - evalNonmonomialF2 m c₂ := by
      unfold evalNonmonomialF2
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.sub_apply, sub_smul]
    rw [hadd, heq, sub_self]
  obtain ⟨k, hk, _, hcoeff⟩ := evalNonmonomialF2_even_val m hsub_ne
  rw [hsub_zero, TruncPoly.zero_coeff] at hcoeff
  exact hcoeff rfl

private lemma mem_nonmonomialF2Subring_iff (m : ℕ) (x : TruncPoly (ZMod 2) m) :
    x ∈ nonmonomialF2Subring m ↔ ∃ c : Fin ((m + 1) / 2) → ZMod 2, evalNonmonomialF2 m c = x := by
  let R : Subring (TruncPoly (ZMod 2) m) :=
    { carrier := Set.range (evalNonmonomialF2 m)
      zero_mem' := ⟨0, by simp [evalNonmonomialF2]⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨c₁ + c₂, ?_⟩
        unfold evalNonmonomialF2
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.add_apply, add_smul]
      neg_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨-c, ?_⟩
        unfold evalNonmonomialF2
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.neg_apply, neg_smul]
      one_mem' := by
        by_cases hm : 0 < m
        · let c0 : Fin ((m + 1) / 2) → ZMod 2 := fun k => if k.1 = 0 then 1 else 0
          refine ⟨c0, ?_⟩
          unfold evalNonmonomialF2
          let z : Fin ((m + 1) / 2) := ⟨0, by omega⟩
          rw [Finset.sum_eq_single z]
          · simp [c0, z]
          · intro k _ hne
            have hk0 : k.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp [c0, hk0]
          · intro hmem; exact absurd (Finset.mem_univ z) hmem
        · refine ⟨0, ?_⟩
          ext j
          exact absurd j.2 (by omega)
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        have hterm : ∀ k₁ k₂ : Fin ((m + 1) / 2),
            (c₁ k₁ • nonmonomialGen m ^ k₁.1) * (c₂ k₂ • nonmonomialGen m ^ k₂.1) ∈
              Set.range (evalNonmonomialF2 m) := by
          intro k₁ k₂
          rw [smul_mul_smul_comm, ← pow_add]
          by_cases hsum : k₁.1 + k₂.1 < (m + 1) / 2
          · let c : Fin ((m + 1) / 2) → ZMod 2 :=
              fun k => if k.1 = k₁.1 + k₂.1 then c₁ k₁ * c₂ k₂ else 0
            refine ⟨c, ?_⟩
            unfold evalNonmonomialF2
            let k₀ : Fin ((m + 1) / 2) := ⟨k₁.1 + k₂.1, hsum⟩
            rw [Finset.sum_eq_single k₀]
            · simp [c, k₀]
            · intro k _ hne
              have hk : k.1 ≠ k₁.1 + k₂.1 := fun h => hne (Fin.ext h)
              simp [c, hk]
            · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
          · refine ⟨0, ?_⟩
            have hge : m ≤ 2 * (k₁.1 + k₂.1) := by omega
            rw [nonmonomialGen_pow_eq_zero_of_ge m (k₁.1 + k₂.1) hge, smul_zero]
            simp [evalNonmonomialF2]
        have hadd_mem : ∀ a b, a ∈ Set.range (evalNonmonomialF2 m) →
            b ∈ Set.range (evalNonmonomialF2 m) → a + b ∈ Set.range (evalNonmonomialF2 m) := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          refine ⟨a + b, ?_⟩
          unfold evalNonmonomialF2
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]
        have hzero_mem : (0 : TruncPoly (ZMod 2) m) ∈ Set.range (evalNonmonomialF2 m) :=
          ⟨0, by simp [evalNonmonomialF2]⟩
        have hsum_mem : ∀ (s : Finset (Fin ((m + 1) / 2)))
            (f : Fin ((m + 1) / 2) → TruncPoly (ZMod 2) m),
            (∀ i ∈ s, f i ∈ Set.range (evalNonmonomialF2 m)) →
            ∑ i ∈ s, f i ∈ Set.range (evalNonmonomialF2 m) := by
          intro s f hf
          classical
          induction s using Finset.induction with
          | empty => simpa using hzero_mem
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact hadd_mem _ _ (hf a (Finset.mem_insert_self a s))
              (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
        unfold evalNonmonomialF2
        rw [Finset.sum_mul]
        refine hsum_mem Finset.univ _ fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine hsum_mem Finset.univ _ fun k₂ _ => hterm k₁ k₂ }
  constructor
  · intro hx
    have hsub : nonmonomialF2Subring m ≤ R := by
      apply Subring.closure_le.mpr
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      by_cases h1 : 1 < (m + 1) / 2
      · let c1 : Fin ((m + 1) / 2) → ZMod 2 := fun k => if k.1 = 1 then 1 else 0
        refine ⟨c1, ?_⟩
        unfold evalNonmonomialF2
        let k1 : Fin ((m + 1) / 2) := ⟨1, h1⟩
        rw [Finset.sum_eq_single k1]
        · simp [c1, k1]
        · intro k _ hne
          have hk : k.1 ≠ 1 := fun h => hne (Fin.ext h)
          simp [c1, hk]
        · intro hmem; exact absurd (Finset.mem_univ k1) hmem
      · refine ⟨0, ?_⟩
        have hm2 : m ≤ 2 := by omega
        have hg0 : nonmonomialGen m = 0 := by
          have h := nonmonomialGen_pow_eq_zero_of_ge m 1 (by omega)
          simpa using h
        rw [hg0]
        simp [evalNonmonomialF2]
    exact hsub hx
  · rintro ⟨c, rfl⟩
    unfold evalNonmonomialF2
    refine sum_mem fun k _ => ?_
    have hpow : nonmonomialGen m ^ k.1 ∈ nonmonomialF2Subring m :=
      pow_mem (Subring.subset_closure rfl) k.1
    have hck : c k = 0 ∨ c k = 1 := by
      generalize c k = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hck with hck | hck
    · rw [hck, zero_smul]
      exact (nonmonomialF2Subring m).zero_mem
    · rw [hck, one_smul]
      exact hpow

/-- **Proposition 1.2(d) (Non-monomial `F_2[[t^2 + t^3]]/(t^m)` subring)**:
`nonmonomialF2Subring m` has exact cardinality `2 ^ ((m + 1) / 2)`, every nonzero difference
`x - y` (`x, y ∈ S`) has even `t`-adic valuation, and for `m ≥ 4` it contains `t^2 + t^3`,
is strictly distinct from `evenSubring (ZMod 2) m`, and omits `t^2`. -/
theorem nonmonomial_f2_subring_card_and_even_val (m : ℕ) :
    Nat.card (nonmonomialF2Subring m) = 2 ^ ((m + 1) / 2) ∧
    (∀ x ∈ nonmonomialF2Subring m, ∀ y ∈ nonmonomialF2Subring m, x ≠ y →
      ∃ k : ℕ, ∃ hk : 2 * k < m,
        (∀ j : Fin m, j.1 < 2 * k → (x - y).coeff j = 0) ∧
        (x - y).coeff ⟨2 * k, hk⟩ ≠ 0) ∧
    (4 ≤ m → nonmonomialGen m ∈ nonmonomialF2Subring m ∧
      nonmonomialGen m ∉ evenSubring (ZMod 2) m ∧
      monomial (F := ZMod 2) m 2 ∉ nonmonomialF2Subring m) := by
  refine ⟨?_, ?_, ?_⟩
  · let φ : (Fin ((m + 1) / 2) → ZMod 2) → nonmonomialF2Subring m :=
      fun c => ⟨evalNonmonomialF2 m c, (mem_nonmonomialF2Subring_iff m _).mpr ⟨c, rfl⟩⟩
    have hbij : Function.Bijective φ := by
      constructor
      · intro c₁ c₂ h
        exact evalNonmonomialF2_injective m (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        rcases (mem_nonmonomialF2Subring_iff m x).mp hx with ⟨c, hc⟩
        exact ⟨c, Subtype.ext hc⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · intro x hx y hy hxy
    have hdiff : x - y ∈ nonmonomialF2Subring m := (nonmonomialF2Subring m).sub_mem hx hy
    rcases (mem_nonmonomialF2Subring_iff m (x - y)).mp hdiff with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0] at hc
      have hzero : evalNonmonomialF2 m 0 = 0 := by simp [evalNonmonomialF2]
      rw [hzero] at hc
      exact hxy (sub_eq_zero.mp hc.symm)
    rw [← hc]
    exact evalNonmonomialF2_even_val m hc_ne
  · intro hm4
    refine ⟨Subring.subset_closure rfl, ?_, ?_⟩
    · intro heven
      have h3 : (nonmonomialGen m).coeff ⟨3, by omega⟩ = 0 :=
        heven ⟨3, by omega⟩ (by dsimp; omega)
      have h3' : (nonmonomialGen m).coeff ⟨3, by omega⟩ = 1 := by
        simp [nonmonomialGen]
      exact one_ne_zero (h3'.symm.trans h3)
    · intro ht2
      rcases (mem_nonmonomialF2Subring_iff m (monomial (F := ZMod 2) m 2)).mp ht2 with ⟨c, hc⟩
      have h1lt : 1 < (m + 1) / 2 := by omega
      let k1 : Fin ((m + 1) / 2) := ⟨1, h1lt⟩
      have heval2 : (evalNonmonomialF2 m c).coeff ⟨2, by omega⟩ = c k1 := by
        rw [evalNonmonomialF2_coeff, Finset.sum_eq_single k1]
        · simp [k1, nonmonomialGen]
        · intro k _ hne
          by_cases hk0 : k.1 = 0
          · have h1c : ((nonmonomialGen m ^ k.1).coeff ⟨2, by omega⟩ : ZMod 2) = 0 := by
              rw [hk0, pow_zero]
              change (if (2 : ℕ) = 0 then (1 : ZMod 2) else 0) = 0
              decide
            rw [h1c, mul_zero]
          · have hk2 : 2 ≤ k.1 := by
              have hne1 : k.1 ≠ 1 := fun h => hne (Fin.ext h)
              omega
            rw [nonmonomialGen_pow_coeff_lt m k.1 ⟨2, by omega⟩ (by dsimp; omega), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ k1) hmem
      have heval3 : (evalNonmonomialF2 m c).coeff ⟨3, by omega⟩ = c k1 := by
        rw [evalNonmonomialF2_coeff, Finset.sum_eq_single k1]
        · simp [k1, nonmonomialGen]
        · intro k _ hne
          by_cases hk0 : k.1 = 0
          · have h1c : ((nonmonomialGen m ^ k.1).coeff ⟨3, by omega⟩ : ZMod 2) = 0 := by
              rw [hk0, pow_zero]
              change (if (3 : ℕ) = 0 then (1 : ZMod 2) else 0) = 0
              decide
            rw [h1c, mul_zero]
          · have hk2 : 2 ≤ k.1 := by
              have hne1 : k.1 ≠ 1 := fun h => hne (Fin.ext h)
              omega
            rw [nonmonomialGen_pow_coeff_lt m k.1 ⟨3, by omega⟩ (by dsimp; omega), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ k1) hmem
      have h2eq : (evalNonmonomialF2 m c).coeff ⟨2, by omega⟩ = 1 := by
        rw [hc]; simp [monomial]
      have h3eq : (evalNonmonomialF2 m c).coeff ⟨3, by omega⟩ = 0 := by
        rw [hc]; simp [monomial]
      exact one_ne_zero (h2eq.symm.trans (heval2.trans (heval3.symm.trans h3eq)))

end NonMonomialF2

section ShiftedSubring

/-- **Theorem 1.2 (Shifted subring zero additive doubling and disjoint product set)**:
For `X_set = t * evenSubring F m` and `Y_set = t^2 * evenSubring F m`:
1. `X_set + X_set = X_set` (zero additive doubling),
2. `X_set * X_set ⊆ Y_set`,
3. `X_set ∩ Y_set = {0}`,
4. Direct-sum injectivity: `x₁ + w₁ = x₂ + w₂` with `x₁, x₂ ∈ X_set` and `w₁, w₂ ∈ Y_set`
   forces `x₁ = x₂ ∧ w₁ = w₂`. -/
theorem shifted_subring_add_zero_doubling_and_mul_disjoint
    (F : Type*) [CommRing F] (m : ℕ) :
    let X_set : Set (TruncPoly F m) :=
      (fun x => tVar F m * x) '' (evenSubring F m : Set (TruncPoly F m))
    let Y_set : Set (TruncPoly F m) :=
      (fun x => monomial (F := F) m 2 * x) '' (evenSubring F m : Set (TruncPoly F m))
    (X_set + X_set = X_set) ∧
    (X_set * X_set ⊆ Y_set) ∧
    (X_set ∩ Y_set = {0}) ∧
    (∀ x₁ ∈ X_set, ∀ x₂ ∈ X_set, ∀ w₁ ∈ Y_set, ∀ w₂ ∈ Y_set,
      x₁ + w₁ = x₂ + w₂ → x₁ = x₂ ∧ w₁ = w₂) := by
  intro X_set Y_set
  have hX_zero : (0 : TruncPoly F m) ∈ X_set :=
    ⟨0, (evenSubring F m).zero_mem, mul_zero _⟩
  have hY_zero : (0 : TruncPoly F m) ∈ Y_set :=
    ⟨0, (evenSubring F m).zero_mem, mul_zero _⟩
  have hX_even_zero : ∀ z ∈ X_set, ∀ j : Fin m, 2 ∣ j.1 → z.coeff j = 0 := by
    rintro z ⟨a, ha, rfl⟩ j hje
    rw [tVar_mul_coeff]
    by_cases hj1 : 1 ≤ j.1
    · simp only [hj1, ↓reduceDIte]
      have hodd : ¬ (2 ∣ (j.1 - 1)) := by
        rcases hje with ⟨k, hk⟩
        omega
      exact ha ⟨j.1 - 1, by omega⟩ hodd
    · simp [hj1]
  have hY_odd_zero : ∀ w ∈ Y_set, ∀ j : Fin m, ¬ (2 ∣ j.1) → w.coeff j = 0 := by
    rintro w ⟨b, hb, rfl⟩ j hjodd
    have ht2 : monomial (F := F) m 2 ∈ evenSubring F m := by
      intro i hi
      have hi2 : i.1 ≠ 2 := fun h => hi (by rw [h])
      simp [hi2]
    exact (evenSubring F m).mul_mem ht2 hb j hjodd
  have hdisj : X_set ∩ Y_set = {0} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzX, hzY⟩
      ext j
      by_cases hje : 2 ∣ j.1
      · exact hX_even_zero z hzX j hje
      · exact hY_odd_zero z hzY j hje
    · rintro rfl
      exact ⟨hX_zero, hY_zero⟩
  refine ⟨?_, ?_, hdisj, ?_⟩
  · ext z
    simp only [Set.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, (evenSubring F m).add_mem ha hb, mul_add (tVar F m) a b⟩
    · intro hz
      exact ⟨z, hz, 0, hX_zero, add_zero z⟩
  · rintro z ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a * b, (evenSubring F m).mul_mem ha hb, ?_⟩
    have ht2 : tVar F m * tVar F m = monomial (F := F) m 2 := by
      simpa [tVar] using (monomial_mul_monomial (F := F) (m := m) (a := 1) (b := 1))
    calc
      monomial (F := F) m 2 * (a * b) = (tVar F m * tVar F m) * (a * b) := by rw [ht2]
      _ = (tVar F m * a) * (tVar F m * b) := by ring
  · rintro x₁ ⟨a₁, ha₁, rfl⟩ x₂ ⟨a₂, ha₂, rfl⟩ w₁ ⟨b₁, hb₁, rfl⟩ w₂ ⟨b₂, hb₂, rfl⟩ heq
    have hdiff_eq : tVar F m * (a₁ - a₂) = monomial (F := F) m 2 * (b₂ - b₁) := by
      rw [mul_sub, mul_sub]
      have h1 := congrArg (fun u => u - tVar F m * a₂ - monomial (F := F) m 2 * b₁) heq
      dsimp only at h1
      have hL : tVar F m * a₁ + monomial (F := F) m 2 * b₁ - tVar F m * a₂ -
          monomial (F := F) m 2 * b₁ = tVar F m * a₁ - tVar F m * a₂ := by abel
      have hR : tVar F m * a₂ + monomial (F := F) m 2 * b₂ - tVar F m * a₂ -
          monomial (F := F) m 2 * b₁ = monomial (F := F) m 2 * b₂ - monomial (F := F) m 2 * b₁ := by
        abel
      rw [← hL, ← hR, h1]
    have hmem : tVar F m * (a₁ - a₂) ∈ X_set ∩ Y_set :=
      ⟨⟨a₁ - a₂, (evenSubring F m).sub_mem ha₁ ha₂, rfl⟩,
        ⟨b₂ - b₁, (evenSubring F m).sub_mem hb₂ hb₁, hdiff_eq.symm⟩⟩
    rw [hdisj, Set.mem_singleton_iff] at hmem
    have hx : tVar F m * a₁ = tVar F m * a₂ := sub_eq_zero.mp (by rw [← mul_sub]; exact hmem)
    have hw : monomial (F := F) m 2 * b₁ = monomial (F := F) m 2 * b₂ :=
      (sub_eq_zero.mp (by rw [← mul_sub, ← hdiff_eq]; exact hmem)).symm
    exact ⟨hx, hw⟩

end ShiftedSubring

end CharpEVSubrings

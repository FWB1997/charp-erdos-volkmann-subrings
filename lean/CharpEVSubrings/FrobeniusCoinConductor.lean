module

public import CharpSumProduct.TruncPolyRing
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CharpEVSubrings

open CharpSumProduct

/-!
# Frobenius Residue Lift, Brauer–Frobenius Conductor, and Top-Scale Dichotomy

Formalization of Proposition 1.3 on `CharpSumProduct.TruncPoly F m`:
1. Frobenius residue lift (`frobenius_residue_lift_pow`, `frobenius_residue_lift_mem_subring`,
   `frobenius_residue_lift_mem_subring_finiteField`).
2. Inductive Brauer bound and Frobenius coin semigroup cover
   (`brauerBound`, `brauer_frobenius_semigroup_cover`, `brauer_bound_le_L_mul_pred`).
3. Subring ideal conductor with and without residue surjectivity
   (`subring_ideal_conductor_of_residue_surj`, `subring_generalized_conductor_no_residue_surj`).
4. Exact subring top-scale dichotomy (`exact_subring_top_scale_dichotomy`) and
   two-generator Sylvester sharpness (`sharpness_two_gen_conductor_bound`).
-/

section FrobeniusLift

private lemma charP_truncPoly_of_pos {F : Type*} {m p : ℕ}
    [CommRing F] [CharP F p] (hm : 0 < m) :
    CharP (TruncPoly F m) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have h0 := congrArg (fun z : TruncPoly F m => z.coeff ⟨0, hm⟩) h
    have hF : (n : F) = 0 := by
      have hnat : ((n : TruncPoly F m).coeff ⟨0, hm⟩) = (n : F) := by
        change (if (0 : ℕ) = 0 then (n : F) else 0) = (n : F)
        simp
      rw [← hnat]
      simpa using h0
    exact (CharP.cast_eq_zero_iff F p n).mp hF
  · intro hdvd
    have hF : (n : F) = 0 := (CharP.cast_eq_zero_iff F p n).mpr hdvd
    ext k
    change (if k.1 = 0 then (n : F) else 0) = 0
    simp [hF]

private lemma pow_coeff_eq_zero_of_lower_zero {F : Type*} {m : ℕ} [CommRing F]
    {y : TruncPoly F m} {s : ℕ}
    (hy : ∀ j : Fin m, j.1 < s → y.coeff j = 0) :
    ∀ n : ℕ, ∀ j : Fin m, j.1 < n * s → (y ^ n).coeff j = 0
  | 0, _, hj => by simp at hj
  | n + 1, j, hj => by
    rw [pow_succ]
    have hprev := pow_coeff_eq_zero_of_lower_zero hy n
    have hj' : j.1 < n * s + s := by simpa [Nat.succ_mul] using hj
    exact coeff_mul_eq_zero_of_lower_zero hprev hy j hj'

private lemma pow_eq_zero_of_coeff_zero_eq_zero {F : Type*} {m Q : ℕ} [CommRing F]
    (hm : 0 < m) {y : TruncPoly F m} (hy0 : y.coeff ⟨0, hm⟩ = 0) (hQ : m ≤ Q) :
    y ^ Q = 0 := by
  have hy1 : ∀ j : Fin m, j.1 < 1 → y.coeff j = 0 := by
    intro j hj
    have hj0 : j = ⟨0, hm⟩ := Fin.ext (show j.1 = 0 by omega)
    rw [hj0]
    exact hy0
  ext j
  simp only [TruncPoly.zero_coeff]
  exact pow_coeff_eq_zero_of_lower_zero hy1 Q j (by simpa using lt_of_lt_of_le j.2 hQ)

/-- Frobenius residue lift in `TruncPoly F m`: if `F` has prime characteristic `p`,
`Q = p ^ k ≥ m`, and the constant term `c = x.coeff 0` satisfies `c ^ Q = c`, then
`x ^ Q = TruncPoly.C c`. -/
theorem frobenius_residue_lift_pow {F : Type*} {m p k : ℕ}
    [CommRing F] [CharP F p] [Fact p.Prime] (hm : 0 < m)
    (x : TruncPoly F m) (hc : (x.coeff ⟨0, hm⟩) ^ (p ^ k) = x.coeff ⟨0, hm⟩)
    (hQ : m ≤ p ^ k) :
    x ^ (p ^ k) = TruncPoly.C (x.coeff ⟨0, hm⟩) := by
  have : CharP (TruncPoly F m) p := charP_truncPoly_of_pos hm
  set c : F := x.coeff ⟨0, hm⟩
  set y : TruncPoly F m := x - TruncPoly.C c
  have hx : x = TruncPoly.C c + y := (add_sub_cancel (TruncPoly.C c) x).symm
  have hy0 : y.coeff ⟨0, hm⟩ = 0 := by
    simp [y, c]
  have hyQ : y ^ (p ^ k) = 0 := pow_eq_zero_of_coeff_zero_eq_zero hm hy0 hQ
  rw [hx, add_pow_char_pow, hyQ, add_zero, ← map_pow, hc]

/-- For any subring `S : Subring (TruncPoly F m)` and `x ∈ S` whose residue `c = x.coeff 0`
is fixed by `p ^ k`-th power with `m ≤ p ^ k`, the constant lift `TruncPoly.C c` belongs to `S`. -/
theorem frobenius_residue_lift_mem_subring {F : Type*} {m p k : ℕ}
    [CommRing F] [CharP F p] [Fact p.Prime] (hm : 0 < m)
    (S : Subring (TruncPoly F m)) {x : TruncPoly F m} (hx : x ∈ S)
    (hc : (x.coeff ⟨0, hm⟩) ^ (p ^ k) = x.coeff ⟨0, hm⟩) (hQ : m ≤ p ^ k) :
    TruncPoly.C (x.coeff ⟨0, hm⟩) ∈ S := by
  rw [← frobenius_residue_lift_pow hm x hc hQ]
  exact S.pow_mem hx (p ^ k)

private lemma pow_card_pow_eq_self {F : Type*} [Field F] [Fintype F] (c : F) :
    ∀ r : ℕ, c ^ ((Fintype.card F) ^ r) = c
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_mul, pow_card_pow_eq_self c r, FiniteField.pow_card]

/-- Finite-field specialization: for any finite field `F` and any subring
`S : Subring (TruncPoly F m)`, the constant lift of the residue of every `x ∈ S` lies in `S`. -/
theorem frobenius_residue_lift_mem_subring_finiteField {F : Type*} {m : ℕ}
    [Field F] [Fintype F] (hm : 0 < m)
    (S : Subring (TruncPoly F m)) {x : TruncPoly F m} (hx : x ∈ S) :
    TruncPoly.C (x.coeff ⟨0, hm⟩) ∈ S := by
  let p : ℕ := ringChar F
  have hchar : CharP F p := ringChar.charP F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  have hcard_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpow_ge : m ≤ (Fintype.card F) ^ m := by
    calc m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (Fintype.card F) ^ m := Nat.pow_le_pow_left hcard_ge m
  have hQ_eq : (Fintype.card F) ^ m = p ^ ((n : ℕ) * m) := by
    rw [hcard, ← pow_mul]
  have hc : (x.coeff ⟨0, hm⟩) ^ (p ^ ((n : ℕ) * m)) = x.coeff ⟨0, hm⟩ := by
    rw [← hQ_eq]
    exact pow_card_pow_eq_self (x.coeff ⟨0, hm⟩) m
  exact frobenius_residue_lift_mem_subring hm S hx hc (hQ_eq ▸ hpow_ge)

end FrobeniusLift

section BrauerFrobenius

/-- Inductive Brauer conductor bound `B_r` on a list of positive integers, matching
`foldr Nat.gcd 0`: for a singleton `[a]`, `brauerBound [a] = 0`; when prepending `a`
to a nonempty tail `tl` with gcd `d_prev`, we add `a * (d_prev / gcd(a, d_prev) - 1)`. -/
def brauerBound : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: tl =>
    let dPrev := (b :: tl).foldr Nat.gcd 0
    let dNew := Nat.gcd a dPrev
    brauerBound (b :: tl) + a * (dPrev / dNew - 1)

private lemma foldr_gcd_pos_of_pos :
    ∀ (as : List ℕ), as ≠ [] → (∀ a ∈ as, 0 < a) → 0 < as.foldr Nat.gcd 0
  | [], hne, _ => (hne rfl).elim
  | [a], _, hpos => by
    simpa using hpos a (by simp)
  | a :: b :: tl, _, hpos => by
    have ha : 0 < a := hpos a (by simp)
    exact Nat.gcd_pos_of_pos_left _ ha

private lemma foldr_gcd_dvd_mem :
    ∀ (as : List ℕ) (a : ℕ), a ∈ as → as.foldr Nat.gcd 0 ∣ a
  | [], _, ha => by simp at ha
  | x :: tl, a, ha => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.gcd_dvd_left a _
    · exact dvd_trans (Nat.gcd_dvd_right x _) (foldr_gcd_dvd_mem tl a hmem)

private lemma exists_mul_modEq_of_coprime {a q n : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ∃ j < q, (j * a) % q = n % q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  let u : (ZMod q)ˣ := hu.unit
  let z : ZMod q := (n : ZMod q) * (u⁻¹ : ZMod q)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  have hmul : (z.val : ZMod q) * (a : ZMod q) = (n : ZMod q) := by
    rw [ZMod.natCast_zmod_val]
    have hau : (a : ZMod q) = (u : ZMod q) := rfl
    rw [hau]
    simp [z, mul_assoc]
  have hcast : ((z.val * a : ℕ) : ZMod q) = (n : ZMod q) := by
    simpa [Nat.cast_mul] using hmul
  exact (ZMod.natCast_eq_natCast_iff' (z.val * a) n q).mp hcast

/-- Every multiple of `g = as.foldr Nat.gcd 0` at least `brauerBound as` belongs to
the additive submonoid generated by `as`. -/
theorem brauer_frobenius_semigroup_cover :
    ∀ (as : List ℕ), as ≠ [] → (∀ a ∈ as, 0 < a) →
      ∀ n : ℕ, brauerBound as ≤ n → as.foldr Nat.gcd 0 ∣ n →
        n ∈ AddSubmonoid.closure (as.toFinset : Set ℕ)
  | [], hne, _, _, _, _ => (hne rfl).elim
  | [a], _, _, n, _, hdvd => by
    simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right] at hdvd
    rcases hdvd with ⟨k, rfl⟩
    have ha : a ∈ AddSubmonoid.closure (([a] : List ℕ).toFinset : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    simpa [nsmul_eq_mul, mul_comm] using AddSubmonoid.nsmul_mem _ ha k
  | a :: b :: tl, _, hpos, n, hn, hdvd => by
    let dPrev := (b :: tl).foldr Nat.gcd 0
    let dNew := Nat.gcd a dPrev
    have htl_pos : ∀ x ∈ (b :: tl), 0 < x := fun x hx => hpos x (by simp [hx])
    have hdPrev_pos : 0 < dPrev := foldr_gcd_pos_of_pos (b :: tl) (by simp) htl_pos
    have ha_pos : 0 < a := hpos a (by simp)
    have hdNew_pos : 0 < dNew := Nat.gcd_pos_of_pos_left dPrev ha_pos
    have hdNew_dvd_a : dNew ∣ a := Nat.gcd_dvd_left a dPrev
    have hdNew_dvd_dPrev : dNew ∣ dPrev := Nat.gcd_dvd_right a dPrev
    let q := dPrev / dNew
    let a' := a / dNew
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hdPrev_pos hdNew_dvd_dPrev) hdNew_pos
    have hcop : Nat.Coprime a' q := Nat.coprime_div_gcd_div_gcd hdNew_pos
    have hdvd' : dNew ∣ n := by simpa [dNew, dPrev] using hdvd
    rcases hdvd' with ⟨n', hn'⟩
    obtain ⟨j, hj_lt, hj_mod⟩ := exists_mul_modEq_of_coprime hq_pos hcop (n := n')
    have hj_le : j ≤ q - 1 := Nat.le_sub_one_of_lt hj_lt
    have hn_bound : brauerBound (b :: tl) + a * (q - 1) ≤ n := by
      simpa [brauerBound, dPrev, dNew, q] using hn
    have hja_le_bound : j * a ≤ a * (q - 1) := by
      calc j * a = a * j := mul_comm j a
        _ ≤ a * (q - 1) := Nat.mul_le_mul_left a hj_le
    have hja_le_n : j * a ≤ n := le_trans hja_le_bound (le_trans (Nat.le_add_left _ _) hn_bound)
    have hrem_ge : brauerBound (b :: tl) ≤ n - j * a := by omega
    have ha_eq : dNew * a' = a := Nat.mul_div_cancel' hdNew_dvd_a
    have hdPrev_eq : dNew * q = dPrev := Nat.mul_div_cancel' hdNew_dvd_dPrev
    have hja'_le_n' : j * a' ≤ n' := by
      have hmul : dNew * (j * a') ≤ dNew * n' := by
        calc dNew * (j * a') = j * (dNew * a') := by ring
          _ = j * a := by rw [ha_eq]
          _ ≤ n := hja_le_n
          _ = dNew * n' := hn'
      exact Nat.le_of_mul_le_mul_left hmul hdNew_pos
    have hq_dvd_sub : q ∣ (n' - j * a') := by
      have hsub : ((n' - j * a' : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hja'_le_n', sub_eq_zero]
        exact ((ZMod.natCast_eq_natCast_iff' (j * a') n' q).mpr hj_mod).symm
      exact (ZMod.natCast_eq_zero_iff (n' - j * a') q).mp hsub
    have hdPrev_dvd_rem : dPrev ∣ (n - j * a) := by
      rcases hq_dvd_sub with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc n - j * a = dNew * n' - j * (dNew * a') := by rw [hn', ha_eq]
        _ = dNew * n' - dNew * (j * a') := by ring_nf
        _ = dNew * (n' - j * a') := (Nat.mul_sub_left_distrib dNew n' (j * a')).symm
        _ = dNew * (q * k) := by rw [hk]
        _ = (dNew * q) * k := by ring
        _ = dPrev * k := by rw [hdPrev_eq]
    have hrem_mem_tl : n - j * a ∈ AddSubmonoid.closure ((b :: tl).toFinset : Set ℕ) :=
      brauer_frobenius_semigroup_cover (b :: tl) (by simp) htl_pos (n - j * a) hrem_ge hdPrev_dvd_rem
    have hmono :
        AddSubmonoid.closure ((b :: tl).toFinset : Set ℕ) ≤
        AddSubmonoid.closure ((a :: b :: tl).toFinset : Set ℕ) := by
      apply AddSubmonoid.closure_mono
      intro x hx
      simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
      exact List.mem_cons_of_mem a hx
    have hrem_mem : n - j * a ∈ AddSubmonoid.closure ((a :: b :: tl).toFinset : Set ℕ) :=
      hmono hrem_mem_tl
    have ha_mem : a ∈ AddSubmonoid.closure ((a :: b :: tl).toFinset : Set ℕ) :=
      AddSubmonoid.subset_closure (by simp)
    have hja_mem : j * a ∈ AddSubmonoid.closure ((a :: b :: tl).toFinset : Set ℕ) := by
      simpa [nsmul_eq_mul] using AddSubmonoid.nsmul_mem _ ha_mem j
    have hadd := AddSubmonoid.add_mem _ hrem_mem hja_mem
    rwa [Nat.sub_add_cancel hja_le_n] at hadd

private lemma brauerBound_le_mul_last_sub_gcd :
    ∀ (as : List ℕ) (hne : as ≠ []) (L : ℕ),
      (∀ a ∈ as, 1 ≤ a ∧ a ≤ L) →
      brauerBound as ≤ L * (as.getLast hne - as.foldr Nat.gcd 0)
  | [], hne, _, _ => (hne rfl).elim
  | [a], _, L, _ => by
    simp [brauerBound]
  | a :: b :: tl, _, L, hbound => by
    let dPrev := (b :: tl).foldr Nat.gcd 0
    let dNew := Nat.gcd a dPrev
    have htl_bound : ∀ x ∈ (b :: tl), 1 ≤ x ∧ x ≤ L := fun x hx => hbound x (by simp [hx])
    have ha_bound : 1 ≤ a ∧ a ≤ L := hbound a (by simp)
    have hih := brauerBound_le_mul_last_sub_gcd (b :: tl) (by simp) L htl_bound
    have htl_pos : ∀ x ∈ (b :: tl), 0 < x := fun x hx => (htl_bound x hx).1
    have hdPrev_pos : 0 < dPrev := foldr_gcd_pos_of_pos (b :: tl) (by simp) htl_pos
    have hdNew_pos : 0 < dNew := Nat.gcd_pos_of_pos_left dPrev ha_bound.1
    have hdNew_dvd_dPrev : dNew ∣ dPrev := Nat.gcd_dvd_right a dPrev
    have hdNew_le_dPrev : dNew ≤ dPrev := Nat.le_of_dvd hdPrev_pos hdNew_dvd_dPrev
    have hlast_mem : (b :: tl).getLast (by simp) ∈ (b :: tl) := List.getLast_mem (by simp)
    have hdPrev_le_last : dPrev ≤ (b :: tl).getLast (by simp) :=
      Nat.le_of_dvd (htl_pos _ hlast_mem) (foldr_gcd_dvd_mem (b :: tl) _ hlast_mem)
    have hstep : dPrev / dNew - 1 ≤ dPrev - dNew := by
      have hmul : dNew * (dPrev / dNew) = dPrev := Nat.mul_div_cancel' hdNew_dvd_dPrev
      have hge : 1 * (dPrev / dNew - 1) ≤ dNew * (dPrev / dNew - 1) :=
        Nat.mul_le_mul_right _ hdNew_pos
      have hdist : dNew * (dPrev / dNew - 1) = dPrev - dNew := by
        rw [Nat.mul_sub_left_distrib, hmul, mul_one]
      omega
    have hterm : a * (dPrev / dNew - 1) ≤ L * (dPrev - dNew) :=
      Nat.mul_le_mul ha_bound.2 hstep
    have hlast_eq : (a :: b :: tl).getLast (by simp) = (b :: tl).getLast (by simp) := rfl
    have hgcd_eq : (a :: b :: tl).foldr Nat.gcd 0 = dNew := rfl
    rw [hlast_eq, hgcd_eq]
    calc brauerBound (a :: b :: tl)
        = brauerBound (b :: tl) + a * (dPrev / dNew - 1) := rfl
      _ ≤ L * ((b :: tl).getLast (by simp) - dPrev) + L * (dPrev - dNew) :=
          Nat.add_le_add hih hterm
      _ = L * (((b :: tl).getLast (by simp) - dPrev) + (dPrev - dNew)) :=
          (Nat.mul_add L _ _).symm
      _ = L * ((b :: tl).getLast (by simp) - dNew) := by
          congr 1; omega

/-- If `as` is a nonempty list of integers in `[1, L]` with `gcd = 1`, then
`brauerBound as ≤ L * (L - 1)`. -/
theorem brauer_bound_le_L_mul_pred (as : List ℕ) (L : ℕ)
    (hne : as ≠ []) (hbound : ∀ a ∈ as, 1 ≤ a ∧ a ≤ L)
    (hgcd : as.foldr Nat.gcd 0 = 1) :
    brauerBound as ≤ L * (L - 1) := by
  have h := brauerBound_le_mul_last_sub_gcd as hne L hbound
  rw [hgcd] at h
  have hlast_le : as.getLast hne ≤ L := (hbound _ (List.getLast_mem hne)).2
  exact le_trans h (Nat.mul_le_mul_left L (Nat.sub_le_sub_right hlast_le 1))

/-- Classic Sylvester–Frobenius sharpness witness: for `a ≥ 2`, the integer
`a * (a - 1) - 1` does not belong to the additive submonoid generated by `{a, a + 1}`. -/
theorem sharpness_two_gen_conductor_bound (a : ℕ) (ha : 2 ≤ a) :
    a * (a - 1) - 1 ∉ AddSubmonoid.closure ({a, a + 1} : Set ℕ) := by
  rcases Nat.exists_eq_add_of_le ha with ⟨k, rfl⟩
  have hchar : ∀ n ∈ AddSubmonoid.closure ({2 + k, 2 + k + 1} : Set ℕ),
      ∃ x y : ℕ, n = x * (2 + k) + y * (2 + k + 1) := by
    intro n hn
    induction hn using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨x₁, y₁, rfl⟩
      rcases hv with ⟨x₂, y₂, rfl⟩
      exact ⟨x₁ + x₂, y₁ + y₂, by ring⟩
  intro hmem
  rcases hchar _ hmem with ⟨x, y, hxy⟩
  have htarget : (2 + k) * (2 + k - 1) - 1 = k * (2 + k) + (k + 1) := by
    have h1 : 2 + k - 1 = k + 1 := by omega
    rw [h1]
    have h2 : (2 + k) * (k + 1) = (k * (2 + k) + (k + 1)) + 1 := by ring
    omega
  have hEq : (x + y) * (2 + k) + y = k * (2 + k) + (k + 1) := by
    calc (x + y) * (2 + k) + y = x * (2 + k) + y * (2 + k + 1) := by ring
      _ = (2 + k) * (2 + k - 1) - 1 := hxy.symm
      _ = k * (2 + k) + (k + 1) := htarget
  have hmod : y % (2 + k) = k + 1 := by
    have h1 : ((x + y) * (2 + k) + y) % (2 + k) = y % (2 + k) := by
      rw [mul_comm, Nat.mul_add_mod]
    have h2 : (k * (2 + k) + (k + 1)) % (2 + k) = k + 1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [← h1, hEq, h2]
  have hy_ge : k + 1 ≤ y := by
    have hle : y % (2 + k) ≤ y := Nat.mod_le y (2 + k)
    omega
  have hge : (k + 1) * (2 + k + 1) ≤ x * (2 + k) + y * (2 + k + 1) :=
    le_trans (Nat.mul_le_mul_right (2 + k + 1) hy_ge) (Nat.le_add_left _ _)
  have hlt : k * (2 + k) + (k + 1) < (k + 1) * (2 + k + 1) := by nlinarith
  omega

end BrauerFrobenius

section SubringConductor

private lemma exists_exact_val_of_mem_closure_pos {F : Type*} {m : ℕ} [Field F]
    (S : AddSubgroup (TruncPoly F m)) (hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (as : List ℕ)
    (hvals : ∀ a ∈ as, ∃ (ha : a < m) (x : TruncPoly F m), x ∈ S ∧
      (∀ j : Fin m, j.1 < a → x.coeff j = 0) ∧ x.coeff ⟨a, ha⟩ ≠ 0) :
    ∀ n ∈ AddSubmonoid.closure (as.toFinset : Set ℕ), 0 < n → ∀ hn : n < m,
      ∃ x ∈ S, (∀ j : Fin m, j.1 < n → x.coeff j = 0) ∧ x.coeff ⟨n, hn⟩ ≠ 0 := by
  intro n hn_mem
  induction hn_mem using AddSubmonoid.closure_induction with
  | mem a ha =>
    intro _ _
    simp only [Finset.mem_coe, List.mem_toFinset] at ha
    obtain ⟨_, x, hxS, hx0, hxne⟩ := hvals a ha
    exact ⟨x, hxS, hx0, hxne⟩
  | zero =>
    intro h0 _
    exact (lt_irrefl 0 h0).elim
  | add u v _ _ hu hv =>
    intro huv_pos huv_lt
    by_cases hu0 : u = 0
    · subst hu0
      simpa using hv (by omega) (by omega)
    · by_cases hv0 : v = 0
      · subst hv0
        simpa using hu (by omega) (by omega)
      · obtain ⟨x, hxS, hx0, hxne⟩ := hu (by omega) (by omega)
        obtain ⟨y, hyS, hy0, hyne⟩ := hv (by omega) (by omega)
        refine ⟨x * y, hS_mul x hxS y hyS, ?_, ?_⟩
        · intro j hj
          exact coeff_mul_eq_zero_of_lower_zero hx0 hy0 j hj
        · have hlead := coeff_mul_lead_of_lower_zero
            (s := (⟨u, by omega⟩ : Fin m)) (k := (⟨v, by omega⟩ : Fin m)) hx0 hy0 huv_lt
          rw [hlead]
          exact mul_ne_zero hxne hyne

private lemma exists_exact_val_of_mem_closure {F : Type*} {m : ℕ} [Field F]
    (S : Subring (TruncPoly F m)) (as : List ℕ)
    (hvals : ∀ a ∈ as, ∃ (ha : a < m) (x : TruncPoly F m), x ∈ S ∧
      (∀ j : Fin m, j.1 < a → x.coeff j = 0) ∧ x.coeff ⟨a, ha⟩ ≠ 0) :
    ∀ n ∈ AddSubmonoid.closure (as.toFinset : Set ℕ), ∀ hn : n < m,
      ∃ x ∈ S, (∀ j : Fin m, j.1 < n → x.coeff j = 0) ∧ x.coeff ⟨n, hn⟩ ≠ 0 := by
  intro n hn_mem hn
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, S.one_mem, fun j hj => by omega, ?_⟩
    simp
  · exact exists_exact_val_of_mem_closure_pos S.toAddSubgroup (fun _ hx _ hy => S.mul_mem hx hy)
      as hvals n hn_mem (by omega) hn

/-- Subring ideal conductor with residue surjectivity: if `S : Subring (TruncPoly F m)`
has surjective residue map `S mod t = F` and contains elements of positive valuations `as`
with `gcd = 1`, then `filtIdeal (min m (brauerBound as)) ≤ S`. -/
theorem subring_ideal_conductor_of_residue_surj {F : Type*} {m : ℕ}
    [Field F] [Fintype F]
    (S : Subring (TruncPoly F m))
    (hsurj : ∀ hm : 0 < m, ∀ c : F, ∃ x ∈ S, x.coeff ⟨0, hm⟩ = c)
    (as : List ℕ) (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a)
    (hgcd : as.foldr Nat.gcd 0 = 1)
    (hvals : ∀ a ∈ as, ∃ (ha : a < m) (x : TruncPoly F m), x ∈ S ∧
      (∀ j : Fin m, j.1 < a → x.coeff j = 0) ∧ x.coeff ⟨a, ha⟩ ≠ 0) :
    ∀ z : TruncPoly F m, z ∈ filtIdeal (K := F) (min m (brauerBound as)) → z ∈ S := by
  have hdesc : ∀ d : ℕ, ∀ k : ℕ, m - k = d → min m (brauerBound as) ≤ k →
      ∀ z : TruncPoly F m, z ∈ filtIdeal (K := F) k → z ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hmk _ z hz
      have hle : m ≤ k := by omega
      have hz0 : z = 0 := by
        ext j
        exact hz j (lt_of_lt_of_le j.2 hle)
      rw [hz0]
      exact S.zero_mem
    | succ d ih =>
      intro k hmk hkmin z hz
      have hkm : k < m := by omega
      have hm_pos : 0 < m := Nat.zero_lt_of_lt hkm
      have hkB : brauerBound as ≤ k := by omega
      have hk_mem : k ∈ AddSubmonoid.closure (as.toFinset : Set ℕ) :=
        brauer_frobenius_semigroup_cover as hne hpos k hkB (by rw [hgcd]; exact one_dvd k)
      obtain ⟨y, hyS, hy0, hyne⟩ := exists_exact_val_of_mem_closure S as hvals k hk_mem hkm
      let c : F := z.coeff ⟨k, hkm⟩ * (y.coeff ⟨k, hkm⟩)⁻¹
      obtain ⟨u, huS, hu0⟩ := hsurj hm_pos c
      have hC_mem : TruncPoly.C c ∈ S := by
        have hlift := frobenius_residue_lift_mem_subring_finiteField hm_pos S huS
        rwa [hu0] at hlift
      let w : TruncPoly F m := TruncPoly.C c * y
      have hwS : w ∈ S := S.mul_mem hC_mem hyS
      have hzw_filt : z - w ∈ filtIdeal (K := F) (k + 1) := by
        intro j hj
        simp only [TruncPoly.sub_coeff, w, TruncPoly.C_mul_coeff]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [hz j hlt, hy0 j hlt, mul_zero, sub_zero]
        · have hjk : j = ⟨k, hkm⟩ := Fin.ext heq
          rw [hjk]
          simp [c, mul_assoc, inv_mul_cancel₀ hyne]
      have hzwS : z - w ∈ S := ih (k + 1) (by omega) (by omega) (z - w) hzw_filt
      have hz_eq : z = (z - w) + w := (sub_add_cancel z w).symm
      rw [hz_eq]
      exact S.add_mem hzwS hwS
  intro z hz
  exact hdesc (m - min m (brauerBound as)) (min m (brauerBound as)) rfl le_rfl z hz

private lemma zmod_smul_mem_addSubgroup {F : Type*} {m p : ℕ}
    [CommRing F] [Algebra (ZMod p) F] [Fact p.Prime]
    (S : AddSubgroup (TruncPoly F m)) (a : ZMod p) {x : TruncPoly F m} (hx : x ∈ S) :
    a • x ∈ S := by
  have hcast : ((a.val : ℕ) : ZMod p) = a := ZMod.natCast_zmod_val a
  rw [← hcast, Nat.cast_smul_eq_nsmul]
  exact S.nsmul_mem hx a.val

/-- Generalized NON-UNITAL subring ideal conductor WITHOUT residue surjectivity and WITHOUT
assuming `1 ∈ S`: if `S : AddSubgroup (TruncPoly F m)` is closed under multiplication
(`hS_mul`), contains `f = finrank (ZMod p) F` elements of valuation `≥ N` whose degree-`N`
coefficients form a `(ZMod p)`-basis of `F`, together with elements of positive valuations `as`
with `gcd = 1`, then `filtIdeal (min m (N + brauerBound as)) ≤ S`. -/
theorem nonunital_subring_generalized_conductor_no_residue_surj {F : Type*} {m p N : ℕ}
    [Field F] [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F] [Module.Finite (ZMod p) F]
    (S : AddSubgroup (TruncPoly F m))
    (hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hN : N < m)
    (b : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F)
    (w : Fin (Module.finrank (ZMod p) F) → TruncPoly F m)
    (hwS : ∀ i, w i ∈ S)
    (hw0 : ∀ i, ∀ j : Fin m, j.1 < N → (w i).coeff j = 0)
    (hwlead : ∀ i, (w i).coeff ⟨N, hN⟩ = b i)
    (as : List ℕ) (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a)
    (hgcd : as.foldr Nat.gcd 0 = 1)
    (hvals : ∀ a ∈ as, ∃ (ha : a < m) (x : TruncPoly F m), x ∈ S ∧
      (∀ j : Fin m, j.1 < a → x.coeff j = 0) ∧ x.coeff ⟨a, ha⟩ ≠ 0) :
    ∀ z : TruncPoly F m, z ∈ filtIdeal (K := F) (min m (N + brauerBound as)) → z ∈ S := by
  have hdesc : ∀ d : ℕ, ∀ k : ℕ, m - k = d → min m (N + brauerBound as) ≤ k →
      ∀ z : TruncPoly F m, z ∈ filtIdeal (K := F) k → z ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hmk _ z hz
      have hle : m ≤ k := by omega
      have hz0 : z = 0 := by
        ext j
        exact hz j (lt_of_lt_of_le j.2 hle)
      rw [hz0]
      exact S.zero_mem
    | succ d ih =>
      intro k hmk hkmin z hz
      have hkm : k < m := by omega
      have hkNB : N + brauerBound as ≤ k := by omega
      let r : ℕ := k - N
      have hrB : brauerBound as ≤ r := by omega
      have hrm : r < m := by omega
      have hNr : N + r = k := by omega
      have hbasis_comb : ∀ c : F, ∃ u ∈ S,
          (∀ j : Fin m, j.1 < N → u.coeff j = 0) ∧ u.coeff ⟨N, hN⟩ = c := by
        intro c
        let u : TruncPoly F m := ∑ i, (b.repr c i) • w i
        refine ⟨u, S.sum_mem fun i _ => zmod_smul_mem_addSubgroup S (b.repr c i) (hwS i), ?_, ?_⟩
        · intro j hj
          have hsum : u.coeff j = ∑ i, (b.repr c i) • (w i).coeff j := by
            change (coeffLin (K := ZMod p) j u) = _
            simp [u, map_sum, map_smul]
          rw [hsum]
          exact Finset.sum_eq_zero fun i _ => by rw [hw0 i j hj, smul_zero]
        · have hsum : u.coeff ⟨N, hN⟩ = ∑ i, (b.repr c i) • (w i).coeff ⟨N, hN⟩ := by
            change (coeffLin (K := ZMod p) ⟨N, hN⟩ u) = _
            simp [u, map_sum, map_smul]
          rw [hsum]
          simp_rw [hwlead]
          exact b.sum_repr c
      by_cases hr0 : r = 0
      · -- Case k = N: directly form linear combination of w i in S (NO 1 ∈ S required!)
        have hkN : k = N := by omega
        obtain ⟨v, hvS, hv0, hvlead⟩ := hbasis_comb (z.coeff ⟨k, hkm⟩)
        have hzv_filt : z - v ∈ filtIdeal (K := F) (k + 1) := by
          intro j hj
          simp only [TruncPoly.sub_coeff]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · rw [hz j hlt, hv0 j (by omega), sub_zero]
          · have hjk : j = ⟨N, hN⟩ := Fin.ext (heq.trans hkN)
            have hjk' : j = ⟨k, hkm⟩ := Fin.ext heq
            rw [hjk, hvlead, ← hjk, hjk', sub_self]
        have hzvS : z - v ∈ S := ih (k + 1) (by omega) (by omega) (z - v) hzv_filt
        have hz_eq : z = (z - v) + v := (sub_add_cancel z v).symm
        rw [hz_eq]
        exact S.add_mem hzvS hvS
      · -- Case k > N (r > 0): nonempty product y ∈ S of valuation r, then v = u * y ∈ S!
        have hr_mem : r ∈ AddSubmonoid.closure (as.toFinset : Set ℕ) :=
          brauer_frobenius_semigroup_cover as hne hpos r hrB (by rw [hgcd]; exact one_dvd r)
        obtain ⟨y, hyS, hy0, hyne⟩ :=
          exists_exact_val_of_mem_closure_pos S hS_mul as hvals r hr_mem (by omega) hrm
        let c : F := z.coeff ⟨k, hkm⟩ * (y.coeff ⟨r, hrm⟩)⁻¹
        obtain ⟨u, huS, hu0, hulead⟩ := hbasis_comb c
        let v : TruncPoly F m := u * y
        have hvS : v ∈ S := hS_mul u huS y hyS
        have hzv_filt : z - v ∈ filtIdeal (K := F) (k + 1) := by
          intro j hj
          simp only [TruncPoly.sub_coeff, v]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · rw [hz j hlt, coeff_mul_eq_zero_of_lower_zero hu0 hy0 j (by omega), sub_zero]
          · have hjk : j = ⟨N + r, by omega⟩ := Fin.ext (show j.1 = N + r by omega)
            have hlead := coeff_mul_lead_of_lower_zero
              (s := (⟨N, hN⟩ : Fin m)) (k := (⟨r, hrm⟩ : Fin m)) hu0 hy0
              (show (⟨N, hN⟩ : Fin m).1 + (⟨r, hrm⟩ : Fin m).1 < m by dsimp; omega)
            rw [hjk, hlead, hulead]
            have hfin : (⟨N + r, by omega⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext hNr
            rw [hfin]
            simp [c, mul_assoc, inv_mul_cancel₀ hyne]
        have hzvS : z - v ∈ S := ih (k + 1) (by omega) (by omega) (z - v) hzv_filt
        have hz_eq : z = (z - v) + v := (sub_add_cancel z v).symm
        rw [hz_eq]
        exact S.add_mem hzvS hvS
  intro z hz
  exact hdesc (m - min m (N + brauerBound as)) (min m (N + brauerBound as)) rfl le_rfl z hz

/-- Unital specialization of `nonunital_subring_generalized_conductor_no_residue_surj`
for `S : Subring (TruncPoly F m)`. -/
theorem subring_generalized_conductor_no_residue_surj {F : Type*} {m p N : ℕ}
    [Field F] [CharP F p] [Fact p.Prime] [Algebra (ZMod p) F] [Module.Finite (ZMod p) F]
    (S : Subring (TruncPoly F m))
    (hN : N < m)
    (b : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F)
    (w : Fin (Module.finrank (ZMod p) F) → TruncPoly F m)
    (hwS : ∀ i, w i ∈ S)
    (hw0 : ∀ i, ∀ j : Fin m, j.1 < N → (w i).coeff j = 0)
    (hwlead : ∀ i, (w i).coeff ⟨N, hN⟩ = b i)
    (as : List ℕ) (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a)
    (hgcd : as.foldr Nat.gcd 0 = 1)
    (hvals : ∀ a ∈ as, ∃ (ha : a < m) (x : TruncPoly F m), x ∈ S ∧
      (∀ j : Fin m, j.1 < a → x.coeff j = 0) ∧ x.coeff ⟨a, ha⟩ ≠ 0) :
    ∀ z : TruncPoly F m, z ∈ filtIdeal (K := F) (min m (N + brauerBound as)) → z ∈ S :=
  nonunital_subring_generalized_conductor_no_residue_surj S.toAddSubgroup
    (fun _ hx _ hy => S.mul_mem hx hy) hN b w hwS hw0 hwlead as hne hpos hgcd hvals

/-- Exact subring top-scale dichotomy: if `|S| ≤ |F|^{(1 - η) m}` with `0 < η < 1`, then
at scale `L = ⌊√(η m)⌋`, `S` cannot simultaneously have residue surjectivity `S mod t = F`
and positive valuations `as` in `[1, L]` with `gcd = 1`. -/
theorem exact_subring_top_scale_dichotomy {F : Type*} {m : ℕ}
    [Field F] [Fintype F]
    (S : Subring (TruncPoly F m)) [Fintype S]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hcard : (Fintype.card S : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 - η) * (m : ℝ)))
    (hsurj : ∀ hm : 0 < m, ∀ c : F, ∃ x ∈ S, x.coeff ⟨0, hm⟩ = c)
    (as : List ℕ) (hne : as ≠ [])
    (hbound : ∀ a ∈ as, 1 ≤ a ∧ a ≤ ⌊Real.sqrt (η * (m : ℝ))⌋₊)
    (hgcd : as.foldr Nat.gcd 0 = 1)
    (hvals : ∀ a ∈ as, ∃ (ha : a < m) (x : TruncPoly F m), x ∈ S ∧
      (∀ j : Fin m, j.1 < a → x.coeff j = 0) ∧ x.coeff ⟨a, ha⟩ ≠ 0) :
    False := by
  let L : ℕ := ⌊Real.sqrt (η * (m : ℝ))⌋₊
  have hpos : ∀ a ∈ as, 0 < a := fun a ha => (hbound a ha).1
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil as hne
  have hL_pos : 1 ≤ L := le_trans (hbound a₀ ha₀).1 (hbound a₀ ha₀).2
  have hB_le : brauerBound as ≤ L * (L - 1) :=
    brauer_bound_le_L_mul_pred as L hne hbound hgcd
  have hηm_nonneg : 0 ≤ η * (m : ℝ) := mul_nonneg hη0.le (Nat.cast_nonneg m)
  have hL_le_sqrt : (L : ℝ) ≤ Real.sqrt (η * (m : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hL_sq : ((L : ℝ)) ^ 2 ≤ η * (m : ℝ) := by
    calc ((L : ℝ)) ^ 2 ≤ (Real.sqrt (η * (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le_sqrt 2
      _ = η * (m : ℝ) := Real.sq_sqrt hηm_nonneg
  have hB_lt_ηm : (brauerBound as : ℝ) < η * (m : ℝ) := by
    have hL_real_pos : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have h1 : (brauerBound as : ℝ) ≤ ((L * (L - 1) : ℕ) : ℝ) := by exact_mod_cast hB_le
    have h2 : ((L * (L - 1) : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hL_pos, Nat.cast_one]
    have h3 : (L : ℝ) * ((L : ℝ) - 1) < (L : ℝ) ^ 2 := by nlinarith
    linarith
  have hB_lt_m : brauerBound as < m := by
    have hm_gt : (brauerBound as : ℝ) < (m : ℝ) := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hηm_le : η * (m : ℝ) ≤ (m : ℝ) := by nlinarith
      linarith
    exact_mod_cast hm_gt
  have hcond : ∀ z : TruncPoly F m, z ∈ filtIdeal (K := F) (brauerBound as) → z ∈ S := by
    have h := subring_ideal_conductor_of_residue_surj S hsurj as hne hpos hgcd hvals
    rwa [min_eq_right hB_lt_m.le] at h
  let emb : (Fin (m - brauerBound as) → F) → S := fun g =>
    ⟨⟨fun j => if hj : brauerBound as ≤ j.1 then g ⟨j.1 - brauerBound as, by omega⟩ else 0⟩,
      hcond _ (fun j hj => by
        have hnot : ¬ brauerBound as ≤ j.1 := by omega
        simp [hnot])⟩
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    ext i
    have hval := congrArg (fun s : S => s.1.coeff ⟨brauerBound as + i.1, by omega⟩) h
    have hge : brauerBound as ≤ brauerBound as + i.1 := Nat.le_add_right _ _
    simpa [emb, hge] using hval
  have hcard_ge : (Fintype.card F) ^ (m - brauerBound as) ≤ Fintype.card S := by
    have hle := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  have hcard_ge_real : ((Fintype.card F : ℝ) ^ ((m - brauerBound as : ℕ) : ℝ)) ≤
      (Fintype.card S : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hcard_ge
  have hexp_lt : (1 - η) * (m : ℝ) < ((m - brauerBound as : ℕ) : ℝ) := by
    rw [Nat.cast_sub hB_lt_m.le]
    linarith
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hpow_lt : (Fintype.card F : ℝ) ^ ((1 - η) * (m : ℝ)) <
      (Fintype.card F : ℝ) ^ ((m - brauerBound as : ℕ) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hq_gt_one hexp_lt
  linarith

end SubringConductor

end CharpEVSubrings

import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.ConjugateDualListCriterion_M65216
import P.TsumEqFinsumCosets_M09678
import P.FractionalIdealEqAddClosure_M32110
import P.ExistsGaussianDecay_M53670
import P.StepStableOfEndpointEq_M35719
import P.MixedEmbeddingPairingEqTrace_M81140
import P.CoeLatticeCombination_M67648

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma gaussian_bound_mono {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have analytic_geometry : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) analytic_geometry
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma summable_mul_of_bounded {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma ideal_covolume_factor_identity (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have lie_103 : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have has_matrix_derivative_at_ratio : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have h_le_6587 : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at h_le_6587 ⊢
  field_simp

theorem periodic_ideal_theta_estimate (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_le_1348 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    exists_aeval_compatible_specialization (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        exists_aeval_compatible_specialization (curve_integrality_corollary (M : Set K))
          (weighted_lattice_coset_sum (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have h_loc_17797 : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      exists_aeval_compatible_specialization S u A y' = ∑' a : S, u a * reindexed_weighted_element.pow_dvd_of_mem_sup_span K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold exists_aeval_compatible_specialization
    refine tsum_congr fun a ↦ ?_
    rw [reindexed_weighted_element.mixed_embedding_gaussian_formula, mul_assoc]
  rw [h_loc_17797, h_loc_17797]
  set h_loc_24247 : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with h_arg_13836
  set ReducedPeriodMatrixBounds : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with h_loc_5358
  obtain ⟨hfin, hnorm⟩ := reindexed_weighted_element.fractional_ideal_index_norm Λ M hΛ hM h_le_1348
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with h_loc_13165
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := reindexed_weighted_element.pow_dvd_of_mem_sup_span K A y with hg
  set g' := reindexed_weighted_element.pow_dvd_of_mem_sup_span K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, reindexed_weighted_element.mixed_space_transform K g b = κ * g' b := fun b ↦ reindexed_weighted_element.mixed_fourier_constant_formula A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := reindexed_weighted_element.exists_gaussian_decay A y hy
  obtain ⟨card_common_zeros_le_of_not_dvd, c2, nor_101, h2⟩ := reindexed_weighted_element.exists_gaussian_decay A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖reindexed_weighted_element.mixed_space_transform K g z‖ ≤ (‖κ‖ * card_common_zeros_le_of_not_dvd) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 nor_101
  have hgd := gaussian_bound_mono g C1 c1 (max C1 (‖κ‖ * card_common_zeros_le_of_not_dvd)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have h_loc_3046 := gaussian_bound_mono (reindexed_weighted_element.mixed_space_transform K g) (‖κ‖ * card_common_zeros_le_of_not_dvd) c2 (max C1 (‖κ‖ * card_common_zeros_le_of_not_dvd)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    reindexed_weighted_element.gaussian_decay_transform_bound N hN g (reindexed_weighted_element.continuous_archimedean_weight A y) _ _ hc hgd h_loc_3046 r
  let lambda_eq_neg_smul_inverse : h_loc_24247 ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let leibniz_defect_le_1 : ReducedPeriodMatrixBounds ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have h_mem_749 : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    summable_mul_of_bounded _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : h_loc_24247 ↦ w a * g (mixedEmbedding K a) := by
    have := (lambda_eq_neg_smul_inverse.summable_iff).2 h_mem_749
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : h_loc_24247, w a * g (mixedEmbedding K a) :=
    (lambda_eq_neg_smul_inverse.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have h_le_5889 : ReducedPeriodMatrixBounds ≤ h_loc_24247 := fun x hx ↦ h_le_1348 hx
  have hC := reindexed_weighted_element.tsum_eq_finsum_cosets h_loc_24247 ReducedPeriodMatrixBounds h_le_5889 hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set local_orbit_comparison : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with h_arg_14239
  have hinner : ∀ r : h_loc_24247 ⧸ ReducedPeriodMatrixBounds.addSubgroupOf h_loc_24247,
      ∑' m : ReducedPeriodMatrixBounds, w (((Quotient.out r : h_loc_24247) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : h_loc_24247) : K) + m)) =
        ∑' b : curve_integrality_corollary (M : Set K), w ((Quotient.out r : h_loc_24247) : K) * local_orbit_comparison⁻¹ *
          (reindexed_weighted_element.mixed_space_transform K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : h_loc_24247) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : h_loc_24247) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : ReducedPeriodMatrixBounds, w ((Quotient.out r : h_loc_24247) : K) *
            g (mixedEmbedding K (((Quotient.out r : h_loc_24247) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : h_loc_24247) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : h_loc_24247) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (h_loc_24247 ⧸ ReducedPeriodMatrixBounds.addSubgroupOf h_loc_24247) := Fintype.ofFinite _
  have qua_113 : ∀ r ∈ (Finset.univ : Finset (h_loc_24247 ⧸ ReducedPeriodMatrixBounds.addSubgroupOf h_loc_24247)),
      Summable fun b : curve_integrality_corollary (M : Set K) ↦ w ((Quotient.out r : h_loc_24247) : K) * local_orbit_comparison⁻¹ *
          (reindexed_weighted_element.mixed_space_transform K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : h_loc_24247) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (summable_mul_of_bounded (fun b : curve_integrality_corollary (M : Set K) ↦ reindexed_weighted_element.mixed_space_transform K g (mixedEmbedding K b))
      (fun b : curve_integrality_corollary (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : h_loc_24247) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum qua_113]
  have key : local_orbit_comparison⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (h_loc_24247 ⧸ ReducedPeriodMatrixBounds.addSubgroupOf h_loc_24247) : ℕ) : ℂ)⁻¹ := by
    rw [h_arg_14239, hκ]
    exact ideal_covolume_factor_identity Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold weighted_lattice_coset_sum
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : h_loc_24247) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : h_loc_24247) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end graded_family_bound_2

end Deduction_1

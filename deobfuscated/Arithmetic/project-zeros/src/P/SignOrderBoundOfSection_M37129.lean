module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577

public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.PrimeProjectionSmul_M57069
public import P.PrimeProjectionSmul_M44379
public import P.AffinePrimeModelMatrixCondition_M81233
public import P.PairingResidueWeights_M05742
public import P.OpenSetRatioComparison_M31794
public import P.LowCoordinateEstimate_M33499
public import P.WeightedIntegerAdmissible_M18887
public import P.RealPlaceFactorCongr_M90316
public import P.DistTranslateScaledSum_M08575
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.RationalShadowApproximation_M36193
public import P.ExistsBoundedLocalIdealExpansion_M70192
public import P.EnergyGapLePerturbedNormSq_M90292
public import P.FinsetSumCharacterCongr_M50030
public import P.DistTranslateScaledSum_M19375
public import P.FiltrationEstimateOfIndep_M13093

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}

private theorem sign_order_distance_nonneg (a b : SignOrderData r) : 0 ≤ sign_order_distance p 1 a b := by
  unfold sign_order_distance com_125.Cone.sum_100 pri_101
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem residue_weight_sq_eq_sign_distance {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (ι : ℕ ↪ ℕ) (w : marked_geometric_fiber) :
    isi_100 (optional_residue_weight S 1 a (residue_sample_1 ι r) w) ^ 2 = sign_order_distance p 1 a a := by
  have hU : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization (ι := ι)
  rw [← pairing_self_eq_norm_sq]
  exact pairing_residue_weights S ha ha hU w

private theorem sign_order_bound_of_section (hW : com_125.pri_102) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → marked_geometric_fiber} (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : marked_geometric_fiber) {y : W.M.F}
    (hy : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W y) :
    filtration_family_condition (padic_marked_fiber_field S U lam ι r ℓ) (optional_residue_weight S 1 a (residue_sample_1 ι r) w ⊞₂ y) ∧
      Mri_100.weighted_witt_matrix_condition (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) (S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)))
        (optional_residue_weight S 1 a (residue_sample_1 ι r) w ⊞₂ y) := by
  refine ⟨?_, PrimeIntegration_1.weighted_matrix_condition_add_2 (S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)).1.symm
    (affine_prime_model_matrix_condition S hW hUo hUI h_loc_2816 ha haU w) (recursive_weight_matrix_condition S hW hUo hUI h_loc_2816 hy)⟩
  have h1 := fiber_weight_of_vanishing S (ι := ι) hW hUo hUI h_loc_2816 hℓ ha haU w
  have h2 := uniform_polynomial_fiber_bound S (ι := ι) (r := r) hW hUo hUI h_loc_2816 hℓ hy
  have hT := projective_filtration_compatible S (ι := ι) (r := r) hW hUo hUI h_loc_2816 hℓ
  rw [ModularMatrixActions.frame_interpolation_constraints (p := p)] at h1 h2 ⊢
  have hei_103 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have h_loc_20358 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_integrable_63 : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨PrimeIntegration_1.weighted_matrix_condition_add_2 (hT.adj_100 _ _ hei_103) h1.1 h2.1, PrimeIntegration_1.weighted_matrix_condition_add_2 (hT.adj_100 _ _ h_loc_20358) h1.2.1 h2.2.1,
    PrimeIntegration_1.weighted_matrix_condition_add_2 (hT.adj_100 _ _ h_integrable_63) h1.2.2 h2.2.2⟩

private theorem open_set_denominator_estimate (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → marked_geometric_fiber} (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) {a : SignOrderData r} (ha : sign_order_condition_1 1 a)
    (period_pairing_add_left_1 : denominator_growth_condition p a) (w v : OnePoint (ZMod p)) :
    0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ w)) (optional_residue_weight S 1 a (residue_sample_1 ι r) (ℓ v)) := by
  have hU : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization (ι := ι)
  have hUT := PrimeUltrascale.sign_order_of_open (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [pairing_residue_weights S hUT ha hU]
    exact sign_order_distance_nonneg _ _
  · have hc : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (ℓ v) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [residue_pairing_compare S hUT ha PrimeUltrascale.prime_sign_of_recursive_bound.1                             period_pairing_add_left_1 hU hc]
    exact sign_order_distance_nonneg _ _

private theorem product_expansion_of_local_factors (hW : com_125.pri_102) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → marked_geometric_fiber} (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    (N : Finset (OnePoint (ZMod p))) {com_108 : OnePoint (ZMod p) → SignOrderData r} (hr : ∀ v, sign_order_condition_1 1 (com_108 v))
    (h_loc_5218 : ∀ v, ∀ i j, ∀ μ ∈ U, com_108 v i j μ = 0) (hrf : ∀ v, denominator_growth_condition p (com_108 v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (optional_residue_weight S 1 (interval_sign_data r U δ σ) (residue_sample_1 ι r) (ℓ w))
      (real_place_factor p N (fun v => optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v with h_arg_1444
  set Y := real_place_factor p N x s with h_loc_21456
  set irreducibility_scalar := S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) with h_arg_13807
  set h_ne_212 := S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1) with h_arg_6039
  have hU : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization (ι := ι)
  obtain ⟨h_loc_8599, h_le_7275, h_le_4045⟩ := S.low_degree_compatible_and_mem_polar (ι := ι) h_loc_2816 0 (r + 1)
  have h_mem_2075 : supported_on_variables (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) irreducibility_scalar := PrimeMass_5.scalar_supported_of_le_low S h_loc_2816.pf le_rfl
  have h_le_7404 : mem_polar_cone_1 irreducibility_scalar := by
    rw [h_arg_13807, PrimeMass_5.scalar_low_eq_sum S h_loc_2816.pf]
    exact (PrimeMass_5.bounded_partial_sums (fun l => PrimeMass_5.cone_of_inseparable_residue_comparison S h_loc_2816.pf (PrimeMass_5.lie_equations_uniformization l)) (r + 1)).1
  have pri_108 : irreducibility_scalar ⊞₂ h_ne_212 = 0 := h_loc_8599
  have h_loc_17811 : h_ne_212 ⊞₂ irreducibility_scalar = 0 := by rw [binary_sum_comm]; exact pri_108
  have h_loc_9611 : ∀ v ∈ N, matrix_family_bilinear_form (x v) irreducibility_scalar = 0 ∧ matrix_family_bilinear_form (x v) h_ne_212 = 0 := by
    intro v wed_100
    obtain ⟨-, h_loc_7254, hyz⟩ := pair_vanishing_of_compatible (PrimeIndexedMeasures.compatible_pair_symm h_loc_8599) ⟨h_le_7275, PrimeIndexedMeasures.eval_condition_iff_supported.2 h_le_4045⟩
      ⟨h_le_7404, PrimeIndexedMeasures.eval_condition_iff_supported.2 h_mem_2075⟩ (hy v wed_100)
    have t1 := ExtendedRiemannHypothesis_1.IndependentFamilies.irreducibility_recursive_step S (ι := ι) h_loc_2816 (hr v) (h_loc_5218 v) (ℓ v)
    have t2 := ExtendedRiemannHypothesis_1.IndependentFamilies.prime_model_comparison S (ι := ι) h_loc_2816 (hr v) (h_loc_5218 v) (ℓ v)
    change 0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v)) irreducibility_scalar at t1
    change 0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v)) h_ne_212 at t2
    have evr_100 := pairing_box_add_of_opposite irreducibility_scalar (optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v)) (y v)
    have blm_100 := pairing_box_add_of_opposite h_ne_212 (optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v)) (y v)
    have o := bilinear_add_nonpos_of_sum_zero pri_108 (x v)
    rw [matrix_family_pairing_comm irreducibility_scalar, matrix_family_pairing_comm irreducibility_scalar, matrix_family_pairing_comm irreducibility_scalar] at evr_100
    rw [matrix_family_pairing_comm h_ne_212, matrix_family_pairing_comm h_ne_212, matrix_family_pairing_comm h_ne_212] at blm_100
    rw [matrix_family_pairing_comm] at h_loc_7254 hyz
    constructor <;> linarith
  have h_loc_12204 : matrix_family_bilinear_form Y irreducibility_scalar = 0 := IntegrablePrimeWeights.real_place_form_eq_zero pri_108 h_loc_9611 s
  have h_loc_13118 : matrix_family_bilinear_form Y h_ne_212 = 0 := IntegrablePrimeWeights.real_place_form_eq_zero h_loc_17811 (fun v wed_100 => (h_loc_9611 v wed_100).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ matrix_family_bilinear_form (x v) (PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ u)) := by
    intro u v wed_100
    have e1 := open_set_denominator_estimate S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : matrix_family_bilinear_form (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ u)) (y v) = 0 :=
      bilinear_form_eq_zero_of_polar_1 (residue_weight_mem_polar_cone S (PrimeUltrascale.sign_order_of_open hW hUo hUI) hU _) (IntegrableFunctions_6.residue_sample_evaluation_condition S (PrimeUltrascale.sign_order_of_open hW hUo hUI) ι _)
        (hy v wed_100)
    have evr_100 := pairing_box_add_of_opposite (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ u)) (optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v)) (y v)
    have blm_100 := pairing_box_add_of_opposite (x v) (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ u)) (((r : ℝ≥0) / 2) • h_ne_212)
    rw [matrix_family_bilinear_form_smul_right, (h_loc_9611 v wed_100).2, mul_zero] at blm_100
    rw [matrix_family_pairing_comm (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ u)) (x v)] at evr_100
    change _ ≤ matrix_family_bilinear_form (x v) (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_ne_212) at blm_100
    have : matrix_family_bilinear_form (x v) (PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ u)) =
        matrix_family_bilinear_form (x v) (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_ne_212) := rfl
    linarith
  have h_mem_1036 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (ℓ w) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have h_loc_21578 : PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ w) ⊞₂ PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ w') = 0 :=
    PrimeUltrascale.open_set_ratio_comparison S hW hUo hUI h_loc_2816 h_mem_1036
  have h_loc_13514 : matrix_family_bilinear_form Y (PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ w)) = 0 := by
    refine IntegrablePrimeWeights.real_place_form_eq_zero h_loc_21578 (fun v wed_100 => ?_) s
    have a1 := exists_ad_nilpotent_eigenvector_of_row_pairings w v wed_100
    have a2 := exists_ad_nilpotent_eigenvector_of_row_pairings w' v wed_100
    have o := bilinear_add_nonpos_of_sum_zero h_loc_21578 (x v)
    constructor <;> linarith
  have h_loc_5361 : HomogeneousEliminationData h_ne_212 irreducibility_scalar Y := by
    have hk := real_place_factor_matrix_condition (C := N) (z := x) (Mri_100.compatible_ring_filtrations.symm h_loc_8599)
      (fun v wed_100 => (sign_order_bound_of_section S hW hUo hUI h_loc_2816 ι hℓ (hr v) (h_loc_5218 v) (ℓ v) (hy v wed_100)).2) s
    exact (Mri_100.compatible_ring_filtrations.filtration_split_iff (Mri_100.compatible_ring_filtrations.symm h_loc_8599) Y).1 hk
  have h_loc_18059 : HomogeneousEliminationData h_ne_212 irreducibility_scalar (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ w)) :=
    (Mri_100.compatible_ring_filtrations.filtration_split_iff (Mri_100.compatible_ring_filtrations.symm h_loc_8599) _).1 (PrimeUltrascale.low_coordinate_estimate S hW hUo hUI h_loc_2816 (ℓ w))
  have h_loc_3072 : matrix_family_bilinear_form Y (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ w)) = 0 := by
    have h := HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h_loc_17811 ((r : ℝ≥0) / 2)) (h_loc_18059.bilinear_rat_smul_left _) (h_loc_5361.bilinear_rat_smul_left _)
    have e : matrix_family_bilinear_form Y (PrimeUltrascale.field_range_le_of_ratios_generate S U lam ι r (ℓ w)) =
        matrix_family_bilinear_form Y (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • h_ne_212) := rfl
    rw [← e, h_loc_13514, matrix_family_bilinear_form_smul_right, h_loc_13118, mul_zero, add_zero] at h
    exact h.symm
  rw [IntegrableFunctions_6.residue_sample_smul S hW hUo hUI h_loc_2816 ι δ σ (ℓ w), matrix_family_pairing_comm]
  have h := HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 pri_108 (σ - δ * (r : ℝ≥0) / 2)) ((h_loc_18059.symm.smul δ).bilinear_rat_smul_left _)
    (h_loc_5361.symm.bilinear_rat_smul_left _)
  rw [h, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h_loc_3072, h_loc_12204, mul_zero, mul_zero, add_zero]

theorem disjoint_open_family_prime_bound (hW : com_125.pri_102) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p ∧ ∃ lam : ℝ≥0, AffineRelationSystem p (recursive_weight_bound (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    {Δ : Type} {Z' : characteristic_locus → Δ} (hZ' : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).filtered_generator_condition Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k)))
            (com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k)))) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k)))
        (fun v => com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k))) 0 + isi_100 (real_place_factor p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W (y v) := fun v wed_100 => bou_100.exists_common_exceptional_integer (hy v wed_100) hZ'
  have hle_123 : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • recursive_weight_bound (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • recursive_weight_bound (U k)) μ ≤ B := fun c T => IntegrableFunctions_6.exists_uniform_weight_sum_bound U hUo c T
  have pol_110 : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      sign_order_condition_1 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k ∈ T, a v k • recursive_weight_bound (U k))) (com_125.Cone.pri_103 1 (∑ k ∈ T, b v k • recursive_weight_bound (U k)))) :=
    fun v T => IntegrableFunctions_6.pairing_prime_projection_one (hle_123 (a v) T).1 (hle_123 (b v) T).1 (hle_123 (a v) T).2 (hle_123 (b v) T).2
  have key : ∀ T : Finset κ,
      isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k ∈ T, a v k • recursive_weight_bound (U k)))
        (com_125.Cone.pri_103 1 (∑ k ∈ T, b v k • recursive_weight_bound (U k)))) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, sign_order_distance p 1 (interval_sign_data r (U k) (projective_weight_sum_2 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (interval_sign_data r (U k) (projective_weight_sum_2 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        isi_100 (real_place_factor p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization (ι := ι)
      have e0 : ∀ v ∈ N, optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k ∈ (∅ : Finset κ), a v k • recursive_weight_bound (U k)))
          (com_125.Cone.pri_103 1 (∑ k ∈ (∅ : Finset κ), b v k • recursive_weight_bound (U k)))) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k ∈ (∅ : Finset κ), a v k • recursive_weight_bound (U k)))
            (com_125.Cone.pri_103 1 (∑ k ∈ (∅ : Finset κ), b v k • recursive_weight_bound (U k))) =
            (0 : ℝ≥0) • sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k ∈ (∅ : Finset κ), a v k • recursive_weight_bound (U k)))
              (com_125.Cone.pri_103 1 (∑ k ∈ (∅ : Finset κ), b v k • recursive_weight_bound (U k))) := by
          funext i j μ
          simp [sign_order_data_of_weights, com_125.Cone.pri_103]
        rw [ht, optional_residue_weight_smul S (pol_110 v ∅) 0 hU', MetricCone.nnreal_zero_smul, binary_sum_comm, box_zero_eq_top]
      rw [real_place_factor_congr_1 e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, h_loc_2816⟩ := (hU k).2.2
      set com_108 : OnePoint (ZMod p) → SignOrderData r := fun v => sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ j ∈ T, a v j • recursive_weight_bound (U j)))
        (com_125.Cone.pri_103 1 (∑ j ∈ T, b v j • recursive_weight_bound (U j))) with h_mem_588
      have hr : ∀ v, sign_order_condition_1 1 (com_108 v) := fun v => pol_110 v T
      have h_loc_5218 : ∀ v, ∀ i j, ∀ μ ∈ U k, com_108 v i j μ = 0 := by
        intro v i j μ hμ
        simp only [h_mem_588, sign_order_data_of_weights, com_125.Cone.pri_103]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, IntegrableFunctions_6.sum_weights_zero_off_indices U hdisj (a v) hk μ hμ,
            IntegrableFunctions_6.sum_weights_zero_off_indices U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, denominator_growth_condition p (com_108 v) := fun v => IntegrableFunctions_6.denominator_growth_sign_order_weights _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => optional_residue_weight S 1 (com_108 v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v with hx
      have h_loc_6107 : ∀ v, sign_order_condition_1 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (a v k • recursive_weight_bound (U k))) (com_125.Cone.pri_103 1 (b v k • recursive_weight_bound (U k)))) := by
        intro v
        have h := pol_110 v {k}
        simpa using h
      have e1 : ∀ v ∈ N, optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ j ∈ insert k T, a v j • recursive_weight_bound (U j)))
          (com_125.Cone.pri_103 1 (∑ j ∈ insert k T, b v j • recursive_weight_bound (U j)))) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v =
          optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 ((fun v => a v k) v • recursive_weight_bound (U k)))
            (com_125.Cone.pri_103 1 ((fun v => b v k) v • recursive_weight_bound (U k)))) (residue_sample_1 ι r) (ℓ v) ⊞₂ x v := by
        intro v wed_100
        rw [Finset.sum_insert hk, Finset.sum_insert hk, IntegrableFunctions_6.sign_order_projected_weights]
        exact IntegrableFunctions_6.filtration_estimate_of_indep S (h_loc_6107 v) (hr v) ι (ℓ v) (hoff v wed_100)
      have hkx : ∀ v ∈ N, filtration_family_condition (padic_marked_fiber_field S (U k) lam ι r ℓ) (x v) := fun v wed_100 =>
        (sign_order_bound_of_section S hW (hU k).1 (hU k).2.1 h_loc_2816 ι hℓ (hr v) (h_loc_5218 v) (ℓ v) (hoff v wed_100)).1
      have exists_compatible_local_transform : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition (S.prime_model_element (recursive_weight_bound (U k)) lam ι 0 (r + 1)) (S.irreducibility_scalar (recursive_weight_bound (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v wed_100 => (sign_order_bound_of_section S hW (hU k).1 (hU k).2.1 h_loc_2816 ι hℓ (hr v) (h_loc_5218 v) (ℓ v) (hoff v wed_100)).2
      rw [real_place_factor_congr_1 e1 s, projective_point_weight_comparison S hW (hU k).1 (hU k).2.1 h_loc_2816 hℓ N (fun v => a v k) (fun v => b v k) hkx exists_compatible_local_transform s,
        norm_add_sq_1, product_expansion_of_local_factors S hW (hU k).1 (hU k).2.1 h_loc_2816 ι hℓ N hr h_loc_5218 hrf hoff _ _ _ s, ih,
        residue_weight_sq_eq_sign_distance S (IntegrableFunctions_6.sign_order_scaled_measure hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := IntegrableFunctions_6.sum_sign_order_distances (r := r) U hUo hdisj N a b
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals

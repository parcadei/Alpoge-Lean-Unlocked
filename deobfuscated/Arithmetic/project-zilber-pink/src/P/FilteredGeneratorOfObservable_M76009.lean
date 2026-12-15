module
public import P.FiniteGroupCoordinateComparison_M87540
public import P.RelativeDifferentialPointBound_M01265
public import P.DistinctCoordinateModuliAux_M12049
public import P.FamilyBoundComponent_M59124
public import P.ExistsUniformTraceBound_M30734
public import P.ResidueMapValuationMatrix_M34458
public import P.FilteredPairCompatible_M28274
public import P.PreservedUnderNonnegShift_M98724
public import P.BallGammaEstimate_M15895
public import P.WeightFamilyIntegralSingle_M37202
public import P.ListSumBound_M02191

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.GaloisSample

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtered_generator_of_observable {Γ Δ : Type} {B : FilteredNilpotentGenerators} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : B.filtered_generator_condition Z) (h' : observable_relation Z' Z) :
    B.filtered_generator_condition Z' :=
  ⟨h.1.smooth_curve_pair_function h', fun a b hab => h' a b (h.2 hab)⟩

theorem observable_pair_swap {Γ Δ : Type} (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : observable_relation (exi_114 Z' Z) (exi_114 Z Z') := fun a b h => by
  have h1 : Z a = Z b := congrArg Prod.fst h
  have h2 : Z' a = Z' b := congrArg Prod.snd h
  simp only [exi_114, h1, h2]

theorem exists_galois_ball_threshold (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.SmallRangeSequence N), (∀ α, K.RelativeDifferentialPointData (N α)) →
    ∀ iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α), siegel_uniformization_1 (fun o α => iterated_ratio_closure α o) → ∀ α : κ,
      weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - sc.T ^ (-4 : ℤ) ≤
        matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (iterated_ratio_closure α))) := by
  obtain ⟨c₀, hc₀⟩ := exists_galois_ball_threshold_3 hH
  refine ⟨max c₀ 1, fun c hc cF w sc g measure_eq_2 σ p κ _ _ K N _ hN h_le_8100 iterated_ratio_closure hL α => ?_⟩
  classical
  haveI : w.W.IsDense := w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  obtain ⟨_, _, _, _, _, hΓ, -⟩ := GaloisAction_12.relative_differential_point_bound K (le_trans (le_max_right _ _) hc) (h_le_8100 α)
    (by linarith [sc.rational_ultrascale_bounds.1])
  obtain ⟨h_loc_20584, hOu, h_loc_3497⟩ := uniform_pair_iff.mp (GaloisAction_12.distinct_coordinate_moduli_aux α hL)
  obtain ⟨m, R, h_loc_7275, h_loc_3017, exists_det_difference_representation, hm⟩ := ball_gamma_estimate K hΓ (h_le_8100 α) h_loc_20584
  have h_loc_19477 : observable_relation (exi_114 (residue_coordinates p (iterated_ratio_closure α)) R) (iterated_ratio_closure α) := fun a b h => by
    have h' : Setoid.ker (iterated_ratio_closure α) a b := h
    rw [← exists_det_difference_representation] at h'
    exact h'
  have h_loc_16937 : observable_relation (residue_coordinates p (iterated_ratio_closure α)) (iterated_ratio_closure α) := fun a b h => congrArg Prod.fst (h_loc_19477 a b h)
  have h_le_3251 : observable_relation R (iterated_ratio_closure α) := fun a b h => congrArg Prod.snd (h_loc_19477 a b h)
  have h_loc_11310 : Indep (exi_114 (residue_coordinates p (iterated_ratio_closure α)) R) (fun o (β : {β // β ≠ α}) => iterated_ratio_closure β o) :=
    h_loc_3497.mono h_loc_19477 (fun _ _ h => h)
  have h2 := (Indep.indep_pair_reassoc (h_loc_11310.symm.mono (fun _ _ h => h) (observable_pair_swap _ _)) h_loc_3017.symm).1
  have h_loc_14366 : Indep (residue_coordinates p (iterated_ratio_closure α)) (fun o => (R o, fun β : {β // β ≠ α} => iterated_ratio_closure β o)) :=
    h2.symm.mono (fun _ _ h => h) (observable_pair_swap _ _)
  obtain ⟨L₀, h_arg_8004, h_arg_2150, h_arg_1749, hdist⟩ :=
    hc₀ c (le_trans (le_max_left _ _) hc) cF w sc g measure_eq_2 σ p κ K α N hN h_le_8100 iterated_ratio_closure hL R h_loc_7275.1 h_loc_14366
  have h_loc_7541 : Indep R (fun o (β : {β // β ≠ α}) => iterated_ratio_closure β o) := h_loc_3497.mono h_le_3251 (fun _ _ h => h)
  have h_le_389 := (Indep.indep_pair_reassoc h_arg_1749 h_loc_7541).2
  obtain ⟨minor_function_space, h_arg_9776, h_arg_1113⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_7275 h_le_389
  have h_loc_23324 : Indep L₀ (fun o (β : {β // β ≠ α}) => iterated_ratio_closure β o) :=
    h_arg_1749.mono (fun _ _ h => h) (fun a b h => congrArg Prod.snd h)
  have hU' : siegel_uniformization_1 (fun o β => Function.update iterated_ratio_closure α L₀ β o) :=
    GaloisAction_12.siegel_uniformization_update iterated_ratio_closure α (uniform_pair_iff.mpr ⟨h_arg_8004, hOu, h_loc_23324⟩)
  have h_loc_8203 : minor_function_space.filtered_generator_condition (fun o β => Function.update iterated_ratio_closure α L₀ β o) := filtered_generator_of_observable h_arg_1113 (fun a b h => by
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    have h2 : ∀ β (hβ : β ≠ α), iterated_ratio_closure β a = iterated_ratio_closure β b := fun β hβ => congrFun (congrArg Prod.snd h) ⟨β, hβ⟩
    funext β
    by_cases hβ : β = α
    · subst hβ
      simp only [Function.update_self]
      exact h1
    · simp only [Function.update_of_ne hβ]
      exact h2 β hβ)
  obtain ⟨h_loc_17107, h_loc_20412⟩ := ultrascale_ball_approximation K N hN (Function.update iterated_ratio_closure α L₀) hU' minor_function_space h_loc_8203
  obtain ⟨local_basis_condition, h_arg_4958, h_arg_1646⟩ := siegel_uniformization_1.periodic_relation_of_coefficients h_loc_20584 h_loc_3497
  have h_loc_21193 := ultrascale_ball_bound K N hN iterated_ratio_closure hL α local_basis_condition h_arg_4958 h_arg_1646
  have h_le_6537 : minor_function_space.top w.W = witt_lift_matrix_condition w.W R := by unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition; rw [h_arg_9776]
  have h_le_2284 : local_basis_condition.top w.W = witt_lift_matrix_condition w.W (iterated_ratio_closure α) := by unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition; rw [h_arg_4958]
  have h_loc_1548 : Loc (residue_coordinates p (iterated_ratio_closure α)) := h_loc_20584.1.smooth_curve_pair_function h_loc_16937
  have h_loc_5611 : witt_lift_matrix_condition w.W (iterated_ratio_closure α) = witt_lift_matrix_condition w.W (residue_coordinates p (iterated_ratio_closure α)) ⊞₂ minor_function_space.top w.W := by
    rw [h_le_6537, ← (independent_sum_and_orthogonality (W := w.W) h_loc_3017).1]
    unfold witt_lift_matrix_condition
    rw [exists_det_difference_representation]
  have h_loc_1940 : observable_relation (residue_coordinates p (iterated_ratio_closure α)) (fun o => (L₀ o, fun β : {β // β ≠ α} => iterated_ratio_closure β o)) := by
    rw [← h_arg_2150]
    intro a b h
    have h1 : L₀ a = L₀ b := congrArg Prod.fst h
    simp only [residue_coordinates, FlatUltrafilterModel.conjugate_integer_family, h1]
  have h_loc_6210 : minor_function_space.filtered_generator_condition (residue_coordinates p (iterated_ratio_closure α)) := filtered_generator_of_observable h_arg_1113 h_loc_1940
  have h_le_274 : Mri_100.weighted_witt_matrix_condition (minor_function_space.top w.W) (minor_function_space.exi_106 w.W) (witt_lift_matrix_condition w.W (residue_coordinates p (iterated_ratio_closure α))) :=
    (weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds minor_function_space (satisfies_masked_bounds.preserved_under_nonneg_shift (valuation_condition_of_local_1 h_loc_1548)) (bou_100.exists_common_exceptional_integer (bounded_parameter_set_of_loc h_loc_1548) h_loc_6210)).1
  have h_loc_23798 : Mri_100.weighted_witt_matrix_condition (minor_function_space.top w.W) (minor_function_space.exi_106 w.W) (minor_function_space.top w.W) := by
    have hon := PrimeIndexedMeasures.evaluation_of_bounded_parameters (W := w.W) h_arg_9776 (bounded_parameter_set_of_loc h_loc_7275.1)
    rw [← h_le_6537] at hon
    exact top_matrix_condition w.toMaskedCoefficientBounds minor_function_space hon
  have h_loc_312 : Mri_100.weighted_witt_matrix_condition (minor_function_space.top w.W) (minor_function_space.exi_106 w.W) (witt_lift_matrix_condition w.W (iterated_ratio_closure α)) := by
    rw [h_loc_5611]
    exact weighted_matrix_condition_add_1 w.toMaskedCoefficientBounds minor_function_space h_le_274 h_loc_23798
  have h_loc_8599 := filtered_pair_compatible w.toMaskedCoefficientBounds minor_function_space
  have h_loc_16477 : witt_lift_matrix_condition w.W (iterated_ratio_closure α) ⊞₂ minor_function_space.exi_106 w.W = witt_lift_matrix_condition w.W (residue_coordinates p (iterated_ratio_closure α)) := by
    rw [h_loc_5611]
    exact h_loc_8599.double_translate_eq_self h_le_274
  have hrR : Mri_100.compatible_ring_filtrations (w.map_105 p (minor_function_space.exi_106 w.W)) (w.map_105 p (minor_function_space.top w.W)) := by
    have h := compatible_pair_smul_generators w.toMaskedCoefficientBounds p minor_function_space 1
    simp only [one_smul] at h
    exact h.symm
  have h_loc_10022 : satisfies_masked_bounds w.toMaskedCoefficientBounds (minor_function_space.exi_106 w.W) := filtered_generators_condition minor_function_space
  have h_loc_1536 : satisfies_masked_bounds w.toMaskedCoefficientBounds (minor_function_space.top w.W) := by rw [h_le_6537]; exact valuation_condition_of_local_1 h_loc_7275.1
  have h_loc_23401 : minor_function_space.exi_106 w.W ⊞₂ minor_function_space.top w.W = 0 := PrimeIndexedMeasures.boundary_add_top_eq_zero minor_function_space
  obtain ⟨-, -, h_loc_19557⟩ := weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p h_loc_10022 h_loc_1536 h_loc_8599.symm h_loc_23401 h_loc_312.symm hrR
  have h_loc_24661 : witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (iterated_ratio_closure α)) =
      w.map_105 p (witt_lift_matrix_condition w.W (iterated_ratio_closure α)) ⊞₂ w.map_105 p (minor_function_space.exi_106 w.W) := by
    rw [← residue_map_valuation_matrix w.toMaskedCoefficientBounds p h_loc_1548, ← h_loc_16477, h_loc_19557]
  have h_mem_1950 : local_basis_condition.top w.W ⊞₂ local_basis_condition.exi_106 w.W = 0 := by rw [binary_sum_comm]; exact PrimeIndexedMeasures.boundary_add_top_eq_zero local_basis_condition
  have h_loc_5126 : satisfies_masked_bounds w.toMaskedCoefficientBounds (local_basis_condition.top w.W) := by rw [h_le_2284]; exact valuation_condition_of_local_1 h_loc_20584.1
  have h_lt_1324 : Mri_100.compatible_ring_filtrations (w.map_105 p (local_basis_condition.top w.W)) (w.map_105 p (local_basis_condition.exi_106 w.W)) := by
    have h := compatible_pair_smul_generators w.toMaskedCoefficientBounds p local_basis_condition 1
    simp only [one_smul] at h
    exact h
  obtain ⟨-, h_arg_4126, -⟩ := weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p h_loc_5126 (filtered_generators_condition local_basis_condition) (filtered_pair_compatible w.toMaskedCoefficientBounds local_basis_condition) h_mem_1950 h_loc_21193 h_lt_1324
  have pol_110 : weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - (sc.T ^ 5)⁻¹ ≤
      matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (w.map_105 p (witt_lift_matrix_condition w.W (iterated_ratio_closure α))) := by
    rw [← h_le_2284, h_arg_4126, h_le_2284]
    exact ultrascale_coordinate_modulus_bound K N hN iterated_ratio_closure hL α
  obtain ⟨-, h_loc_19530, -⟩ := weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p h_loc_10022 h_loc_1536 h_loc_8599.symm h_loc_23401 h_loc_17107.symm hrR
  have h_loc_13104 : matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α L₀))) (w.map_105 p (minor_function_space.exi_106 w.W)) = 0 := by
    rw [h_loc_19530, matrix_family_pairing_comm]
    exact h_loc_20412
  have h_loc_22210 : 100 ≤ sc.T := by
    rw [K.T_eq]
    exact le_trans K.hundred_le_parameter (le_self_pow₀ (by linarith [K.hundred_le_parameter]) (by norm_num))
  have h_loc_13560 : measure_eq_2 ≤ sc.T := by
    rw [K.T_eq]
    exact le_self_pow₀ (by linarith [K.hundred_le_parameter]) (by norm_num)
  have h_le_4430 : Real.log m ≤ sc.T := by
    have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
    have hd : (Fintype.card w.D : ℝ) * Real.log (N α) ≤ measure_eq_2 := (h_le_8100 α).2.2.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have h1 : Real.log m ≤ Real.log ((N α : ℝ) ^ Fintype.card w.D) :=
        Real.log_le_log (by exact_mod_cast hpos) hm
      rw [Real.log_pow] at h1
      linarith
  have h_loc_6445 : isi_100 (w.map_105 p (minor_function_space.exi_106 w.W)) ≤ sc.T := by
    rw [restriction_commutes w.toMaskedCoefficientBounds p minor_function_space, (norm_pairing_dist_of_sum_eq_zero (FilteredNilpotentGenerators.adj_100 (W := w.A.res p.1.P) minor_function_space)).1]
    have htop : minor_function_space.top (w.A.res p.1.P) = witt_lift_matrix_condition (w.A.res p.1.P) R := by unfold FilteredNilpotentGenerators.top witt_lift_matrix_condition; rw [h_arg_9776]
    have hsq : isi_100 (minor_function_space.top (w.A.res p.1.P)) ^ 2 ≤ sc.T := by
      rw [htop, local_value_sq_eq h_loc_7275.1, h_loc_7275.H, Fintype.card_fin]
      exact h_le_4430
    have h0 := matrix_norm_nonneg (minor_function_space.top (w.A.res p.1.P))
    nlinarith
  have hlip := pairing_sub_le_dist_mul_norm (w.map_105 p (minor_function_space.exi_106 w.W)) (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α L₀)))
    (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure))
  rw [matrix_family_pairing_comm (w.map_105 p (minor_function_space.exi_106 w.W)) (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α L₀))), h_loc_13104] at hlip
  have height_bound_prod : isi_100 (w.map_105 p (minor_function_space.exi_106 w.W)) *
      dist (w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α L₀))) (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) ≤
      sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
    mul_le_mul h_loc_6445 hdist dist_nonneg (by linarith)
  have hb : -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) ≤
      matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (w.map_105 p (minor_function_space.exi_106 w.W)) := by
    rw [matrix_family_pairing_comm]
    linarith
  have h_loc_18580 : 0 < sc.T := by linarith
  have four_tuple_coordinates : sc.T ^ (-4 : ℤ) = (sc.T ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_loc_13042 : sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) = 24 * (sc.T ^ 8)⁻¹ := by
    rw [zpow_neg]
    norm_cast
    field_simp
    ring
  have key : (sc.T ^ 5)⁻¹ + 24 * (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 4)⁻¹ := by
    have integral_polynomial_hypothesis_of_aux_conditions : (sc.T ^ 5)⁻¹ = sc.T ^ 3 * (sc.T ^ 8)⁻¹ := by field_simp
    have finite_prime_condition_of_max_valuation_diff : (sc.T ^ 4)⁻¹ = sc.T ^ 4 * (sc.T ^ 8)⁻¹ := by field_simp
    rw [integral_polynomial_hypothesis_of_aux_conditions, finite_prime_condition_of_max_valuation_diff]
    have hi : 0 < (sc.T ^ 8)⁻¹ := by positivity
    have h3 : 1 ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have h4 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have hle : sc.T ^ 3 + 24 ≤ sc.T ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hi.le]
  rw [h_loc_24661]
  calc weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - sc.T ^ (-4 : ℤ)
      ≤ (weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - (sc.T ^ 5)⁻¹) +
          -(sc.T * (6 * (4 * sc.T ^ (-9 : ℤ)))) := by rw [four_tuple_coordinates, h_loc_13042]; linarith
    _ ≤ matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (w.map_105 p (witt_lift_matrix_condition w.W (iterated_ratio_closure α))) +
          matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (w.map_105 p (minor_function_space.exi_106 w.W)) := add_le_add pol_110 hb
    _ ≤ _ := pairing_box_add_of_opposite _ _ _

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure

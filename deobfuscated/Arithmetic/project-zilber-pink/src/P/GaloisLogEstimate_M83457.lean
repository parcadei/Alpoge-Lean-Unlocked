module
public import P.GaloisCongruenceAndLocalMeasureEstimat_M83155
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.UniformResiduePairReduction_M26792
public import P.HouseSubLe_M77593
public import P.FieldDegreeScaleBound_M80765
public import P.TraceBoundObservableOfProjection_M48425
public import P.ExistsIntegralLiftOfInteger_M45933
public import P.GaloisCoordinateApply_M07334
public import P.EvenResidueUniformization_M67245
public import P.DistScaledTupleExtensionLe_M11148
public import P.CardBadProjectiveTuples_M60577
public import P.MeanLeRootMeanSquare_M70072
public import P.IntegerResidueLogBound_M96857
public import P.UniformizationPairIff_M90663

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.PrimeMeasureWeights

set_option maxHeartbeats 800000 in
theorem galois_log_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : galois_congruence_and_local_measure_estimates L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ h_loc_5707 hq hlq h_loc_6240
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.card_eq_finrank_1
  rw [← hdc] at h_loc_5707 h_loc_6240 ⊢
  set d := Fintype.card w.D with h_arg_11332
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.extension_set_of_finset ^ 10 ≤ S := hR.2.2
  have hIn : w.GeneratedFunctionAlgebra ω := hR.2.1
  have hc1 : 100 ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have exists_normalized_moment_derivative : 1 ≤ d := w.one_le_card_domain
  have h_le_6417 : (d : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have hD : 0 < d := exists_normalized_moment_derivative
  have polynomial_field_data : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) h_loc_6240
    omega
  have h_le_5311 : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_loc_5769 : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have h_mem_1528 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have h_le_6454 : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast h_le_5311
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ h_le_6454 (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := h_loc_5707.valuation_estimate_of_local_coordinates with hT
  have h_loc_10325 := h_loc_5707.1
  refine ⟨T.V β N', T.complex_realization_estimate β h_le_5311 hN2 hS1 polynomial_field_data hIn h_loc_10325 (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk prime_condition_of_integral_matrix submodule_independence hBS hn om hom hle exists_square_parameter_configuration _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.field_degree_scale_bound hS hc hc1 exists_normalized_moment_derivative h_le_6417 ht hk prime_condition_of_integral_matrix (h_loc_10325 P hP).1 (h_loc_10325 P hP).2 hq' h_loc_5769
  obtain ⟨-, ⟨hle_101, h_loc_3057, -, h3, -, h_lt_248, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast submodule_independence
  have he0 : 0 < e := by positivity
  have h_lt_1240 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : PositiveScaleParameters t ((k : ℝ) * t) e S k i₀ n om :=
    { prime_measure_estimate_pos := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      log_node_product_eq_sum := rfl
      ramification_index_pos := he0
      linear_count_le_log_cube := h_lt_1240
      measure_eq_of_bound := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      concatenate_intervals := hom
      valuation_bound_of_four_term_relation := hle
      exists_square_configuration := exists_square_parameter_configuration }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_loc_10325 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.integral_size_bound Y N' := by
    unfold FlatUltrafilterModel.integral_size_bound
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n),
      siegel_uniformization_1 (exi_114 (E 0) (E 1)) ∧ w.prime_power_residue_condition_1 P n (local_component_lifting S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I)],
        Nonempty (GeneralPosition_1.ThetaResidueMeasureData (w.sys P (h7 P hP)) n (E 0) (T.residue_observable_transform P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.prime_index_window_1 Y N') (Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I) (T.indexed_galois_residue_set β P n (w.galois_degree_bound Y S) k)
          (w.encode_integral_pair β (H' := w.galois_degree_bound Y S)) (w.galois_integral_label β (H' := w.galois_degree_bound Y S)) (T.prime_conjugate_data β P (H' := w.galois_degree_bound Y S))
          (T.height_estimate_of_quartic_duplication P n) (T.Ari_100 β N') (LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k) (1 / k) (S⁻¹ ^ 30) S (w.galois_error_bound S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.galois_growth_bound Y S) (1 / (w.galois_degree_bound Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, mem_base_of_mem_dvr_localizations, prime_measure_eq_4, h_arg_10169, -, exh_100⟩, ⟨h_le_7260, -, h_loc_11788, h_loc_24669, h_le_6846, -, hζ'⟩, -,
      ⟨h_loc_6042, hQ, -, h_le_1767, h_mem_1138, -, h_le_3157, -⟩, ⟨parameter_pos_1, h_loc_12195, hδ1, -⟩, ⟨h_loc_8439, coordinate_height_bound_one⟩, -⟩ := num P hP
    have h_loc_12612 := (h_loc_10325 P hP).1
    have h_loc_18812 : (P : ℕ) ≤ 2 * Y := by
      have h1 := (h_loc_10325 P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have h_mem_1528 : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, h_loc_22855, -, h_arg_6789⟩ := T.exists_prime_power_coordinate_pair β h_le_5311 hN2 (hIn hP) h_loc_12612 h_loc_6042
    have h_loc_12803 : siegel_uniformization_1 (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact uniformization_pair_iff.2 h_loc_22855
    have h_loc_1940 : w.prime_power_residue_condition_1 P n (LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N') E (T.V β N') :=
      ⟨h_loc_12803, fun α => by unfold LogarithmicScaleBounds_1.hypersurface_stabilizer_condition; exact_mod_cast h_arg_6789 α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have exists_uniform_witt_lifts := T.prime_power_residue_transfer β hIn hP hn1 h_loc_1940
    have hτ1 : w.galois_error_bound_1 S P n Y N' ≤ 1 :=
      h_le_3157.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have h_loc_6445 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) exh_100
    have hL := T.prime_window_power_estimate β (k := k) hIn hP hn1 h_le_5311 hN2 h_loc_12612 h_loc_18812 hQ hS hc hc1 h_le_6417 hζ' h_loc_1940 hτ1 h_le_7260 h_loc_24669 h_le_6846
      (by omega) h_loc_6445
    obtain ⟨hcard, -⟩ := T.duplicated_residue_not_mem β P n (w.galois_degree_bound Y S) k (by omega)
    have h_le_5388 : isi_100 (witt_lift_matrix_condition (w.core P).W' (fin_110 (w.prime_index_window_1 Y N'))) + 1 ≤ S := by
      have h1 := (integer_residue_log_bound (w.core P).W' h_le_5311 hM2).1
      change isi_100 (witt_lift_matrix_condition (w.core P).W' (fin_110 (com_125.prime_index_window Y (w.integral_size_bound Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) exh_100
    refine ⟨E, h_loc_22855, ⟨h_loc_12803, fun α => (h_loc_1940.2 α).trans h_mem_1138⟩, ?_⟩
    exact GeneralPosition_1.even_residue_uniformization (w.sys P (h7 P hP)) w.exists_int_of_linear_tests hyps (uniformization_pair_iff.1 exists_uniform_witt_lifts.1)
      (fun i => T.coefficients_supported_on_prime_window β h_le_5311 hN2 i) exists_uniform_witt_lifts hL hcard hS1 hnS hnp h_le_5388 mem_base_of_mem_dvr_localizations (coordinate_height_bound_one.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) h_loc_8439 prime_measure_eq_4 h_arg_10169 h_le_1767 parameter_pos_1 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) h_loc_12195 hδ1
      (by positivity)
  choose E h_loc_22855 h_loc_6884 hI using hex
  have exi_115 : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I)],
        Nonempty (GeneralPosition_1.ThetaResidueMeasureData (w.sys P (h7 P hP)) n (E P hP 0) (T.residue_observable_transform P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.prime_index_window_1 Y N') (Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I) (T.indexed_galois_residue_set β P n (w.galois_degree_bound Y S) k)
          (w.encode_integral_pair β (H' := w.galois_degree_bound Y S)) (w.galois_integral_label β (H' := w.galois_degree_bound Y S)) (T.prime_conjugate_data β P (H' := w.galois_degree_bound Y S))
          (T.height_estimate_of_quartic_duplication P n) (T.Ari_100 β N') (LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k) (1 / k) (S⁻¹ ^ 30) S (w.galois_error_bound S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.galois_growth_bound Y S) (1 / (w.galois_degree_bound Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, h_loc_7444⟩ := exi_115.exists
  haveI : Finite (Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I) := Lift.finite_coordinate_stabilizer_finite _ _
  letI : Fintype (Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have h_loc_2879 := T.galois_height_error_bound β hc1 h_le_6417 hζ hS h3 h_lt_248
  have h_mem_1440 := T.galois_coordinate_height_bound β hc1 h_le_6417 hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.galois_degree_bound Y S))) × Lift.finite_coordinate_stabilizer (fin_110 (w.prime_index_window_1 Y N')) I, inferInstance,
    ⟨w.initial_coordinate_embedding h_loc_3057⟩, T.bounded_house_parameters β N' t (1 / 2 + e.toNNReal) h_le_5311 hN2 hD h_loc_3057 hθ hθ₁ h_loc_2879 h_mem_1440, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_loc_7444 P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨h_arg_11755, h_arg_474⟩⟩ := num P hP
  have hs := NonarchimedeanMeasure.galois_prime_window_estimate T β (h7 P hP) hIn hP hn1 (h_loc_22855 P hP) F h_le_5311 hN2 hD h_loc_3057 hθ hθ₁ h_loc_2879 h_mem_1440
    h_arg_11755 h_arg_474 hS1
  exact ⟨hs.1, E P hP, h_loc_6884 P hP, hs.2⟩

end com_125.Field.Quantitative_1

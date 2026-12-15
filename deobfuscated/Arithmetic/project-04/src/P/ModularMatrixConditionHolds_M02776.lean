import Mathlib
import P.WittCoordinateLift_M28223
import P.WeierstrassBoundOfCombinedConditions_M66642
import P.CurveHeightBoundOfCondition_M79135
import P.FrameSubNeZero_M36858
import P.ExplicitGrowthBound_M86995
import P.WeierstrassFieldConditionHolds_M29465
import P.DedekindWeierstrassConditionHolds_M33585
import P.AnalyticPolynomialHolds_M82181
import P.JointObservableFiltration_M81695
import P.AdditiveValuationEqNegLog_M39547
import P.OneLeAbsNormHeightOnePrime_M47083
import P.ScaledCorrectionsMemValuationSubring_M39209
import P.WeierstrassConditionOfFiltration_M83404
import P.ModularCurveArithmetic_M68948

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.SemilinearNormComparison.WeierstrassArithmetic_1

open residue_matrix_condition_6 residue_matrix_condition_6.F residue_matrix_condition_6.G NumberField IsDedekindDomain

def dedekind_weierstrass_condition_13 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], elliptic_height_bound_condition (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : WittCoordinateLift W),
      SmoothHomogeneousPresentation W N T → is_admissible_complex_vector A B (Module.finrank ℚ K) ^ shifted_commutator_sandwich_eq_zero < N → ∀ fr : Frame W,
        fr.H ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) * (Core.valuation_intertwining_error_le (is_admissible_complex_vector A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem dedekind_condition_of_dimension (h_le_5286 : weierstrass_integrality_condition) (h_arg_12593 : G.dedekind_domain_hypothesis) (h_loc_12389 : G.dedekind_field_condition_51) (dimension_eq : dedekind_weierstrass_condition_1) (dimension_eq_1 : weierstrass_dedekind_condition_3) :
    dedekind_weierstrass_condition_13 := by
  intro A B hA K _ _ hU W _ N T h_loc_24702 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := admissible_bound_ge_thousand_twenty_four hA B hd
  have h_le_1119 : 0 < N := h_loc_24702.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
  have hK0 : fr.frame_polynomial_map ≠ 0 := fun h => WeierstrassModel_1.frame_lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.frame_polynomial_map ≠ 1 := fun h => WeierstrassModel_1.frame_lambda_ne_one fr (congrArg Subtype.val h)
  let analytic_at_of_local_condition : rat_adjoin_element fr.frame_polynomial_map := ⟨fr.frame_polynomial_map, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_loc_19828 : analytic_at_of_local_condition ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have hei_103 : analytic_at_of_local_condition ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have h_le_5497 : Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) ≤ Module.finrank ℚ (preserves_product_and_polynomial W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (rat_adjoin_element fr.frame_polynomial_map).val.toLinearMap) Subtype.val_injective
  have hd' := h_le_5286 K W
  have hle_119 := hU (rat_adjoin_element fr.frame_polynomial_map) (h_le_5497.trans hd') analytic_at_of_local_condition h_loc_19828 hei_103
  clear hU
  generalize h_arg_1200 : is_admissible_complex_vector A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_5368 := WeierstrassModel_1.one_le_log_six_mul h_le_1119
  have hM : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) := by
    have : 1 ≤ Core.valuation_intertwining_error_le k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight_1 fr.lam + 1 := rfl
  have hh := NumberFieldExtension_2.affine_height_nonneg_2 fr.lam
  have log_height_linear_family : affineHeight_1 analytic_at_of_local_condition = affineHeight_1 fr.lam := by
    have a := number_field_local_condition_holds_1 (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W) (algebraMap (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W)) analytic_at_of_local_condition
    have b := number_field_local_condition_holds_1 (preserves_product_and_polynomial W) (AlgebraicClosure K) (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)) fr.frame_polynomial_map
    have a' : affineHeight_1 fr.frame_polynomial_map = affineHeight_1 analytic_at_of_local_condition := a
    have b' : affineHeight_1 fr.lam = affineHeight_1 fr.frame_polynomial_map := b
    exact (b'.trans a').symm
  rw [log_height_linear_family] at hle_119
  have form_nonneg_of_mem : 1 ≤ Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) := Module.finrank_pos
  have hfr := h_arg_12593 (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W) (algebraMap (rat_adjoin_element fr.frame_polynomial_map) (preserves_product_and_polynomial W)) analytic_at_of_local_condition h_loc_19828 hei_103
  have hr0 := (h_loc_12389 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition h_loc_19828 hei_103).1
  have hR := (h_loc_12389 (preserves_product_and_polynomial W) fr.frame_polynomial_map hK0 hK1).1
  have h_loc_7286 := dimension_eq K W N T h_loc_24702 fr
  have h_loc_21666 := dimension_eq_1 K W N T h_loc_24702 fr k hk
  rw [hH] at h_loc_7286 h_loc_21666 ⊢
  have h_loc_12983 : (Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) : ℝ) * number_field_height_1 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition ≤
      (Module.finrank ℚ (preserves_product_and_polynomial W) : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map := hfr
  generalize Module.finrank ℚ (rat_adjoin_element fr.frame_polynomial_map) = n0 at *
  generalize Module.finrank ℚ (preserves_product_and_polynomial W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_loc_4055 : (1 : ℝ) ≤ n0 := by exact_mod_cast form_nonneg_of_mem
  have h_loc_1497 : (n0 : ℝ) ≤ d' := by exact_mod_cast h_le_5497
  have h_loc_21113 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_loc_21666 with h | h | h
  · have : (1 : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.valuation_intertwining_error_le k : ℝ) ≤ (Core.valuation_intertwining_error_le k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_le_5368
    nlinarith
  · exfalso
    have h1 := WeierstrassModel_1.error_pow_nine_le k hk
    have h2 : (16 * Core.valuation_intertwining_error_le k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.valuation_intertwining_error_le k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_le_1732 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_loc_1497 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_loc_21113 _
      have curve_point_vanishing_of_fiber_hypotheses : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← h_arg_1200]; exact Nat.le_ceil _
      have integer_ring_criterion_of_saturation : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have curve_point_bound_of_auxiliary_bounds : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 integer_ring_criterion_of_saturation) (by linarith)
      have valuation_extension_of_approximation : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_loc_19435 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_loc_13566 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold shifted_commutator_sandwich_eq_zero; norm_num)) hN)
        exact_mod_cast this
      have h_loc_21313 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_loc_13566 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 h_loc_21313
    have exc_100 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h_le_6721 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_loc_8684 : number_field_height_1 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition ≤ (d' : ℝ) * number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map := by nlinarith
    have key := WeierstrassModel_1.weierstrass_parameter_bound (A * (n0 : ℝ) ^ B) d' k (Core.valuation_intertwining_error_le k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (number_field_height_1 (preserves_product_and_polynomial W) fr.frame_polynomial_map) (number_field_height_1 (rat_adjoin_element fr.frame_polynomial_map) analytic_at_of_local_condition)
      (weierstrass_field_constant (rat_adjoin_element fr.frame_polynomial_map)) (affineHeight_1 fr.lam) (by positivity) (by linarith) h_le_1732 hk' hM (by positivity) h_loc_19435 exc_100 h_le_6721
      h_le_5368 hh hR h_loc_8684 h_loc_7286 h hle_119
    have : 0 ≤ affineHeight_1 fr.lam + 1 := by linarith
    linarith

theorem weierstrass_estimate_of_dedekind (h_le_4490 : G.automorphic_forms_1) (h_ne_zero_861 : dedekind_weierstrass_condition_13) : elliptic_height_condition_3 := by
  intro A B hA K _ _ hU W _ N hS
  by_cases hN : N ≤ is_admissible_complex_vector A B (Module.finrank ℚ K) ^ shifted_commutator_sandwich_eq_zero
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := admissible_bound_ge_thousand_twenty_four hA B hd
    have h_le_1119 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have h_loc_24702 : SmoothHomogeneousPresentation W N T := ⟨h_le_1119, hT, hσ⟩
    obtain ⟨fr⟩ := dedekind_weierstrass_condition_holds_5 K W
    have h1 := h_ne_zero_861 A B hA K hU W N T h_loc_24702 hN fr
    have hj := WeierstrassModel_1.j_invariant_eq_lambda fr
    have h2 := number_field_local_condition_holds_1 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_le_4490 (AlgebraicClosure K) fr.lam (WeierstrassModel_1.frame_lambda_ne_zero fr) (WeierstrassModel_1.frame_lambda_ne_one fr)
    rw [← hj, h2] at h3
    exact WeierstrassModel_1.height_le_pow_mul _ hk _ _ _ (WeierstrassModel_1.one_le_log_six_mul h_le_1119) h3 h1

theorem modular_bound_of_weierstrass_estimate (h0 : elliptic_height_condition_3) : elliptic_torsion_condition_1 := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N h_loc_15807 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_loc_15426 : (1024 : ℝ) ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast admissible_bound_ge_thousand_twenty_four hA B hd
  have hdk := NumberFieldExtension_2.degree_le_admissible_bound hA B (Module.finrank ℚ K)
  have h_loc_7060 := hIE K W N h_loc_15807 hS
  have h_loc_19828 := h0 A B hA K hU W N hS
  generalize shifted_commutator_sandwich_eq_zero = e at h_loc_19828 ⊢
  set k : ℝ := (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have ten_101 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [ten_101]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_loc_19828 with h1 | h2
  · have h_loc_21736 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have int_109 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have matrix_submodule_bound_combined : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans matrix_submodule_bound_combined
    have map_zeta_ratio : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans int_109
    have hZ2 := Real.self_le_rpow_of_one_le map_zeta_ratio (by linarith : (1 : ℝ) ≤ 2 * κ)
    have nor_101 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have log_height_linear_family : 0 ≤ affineHeight_1 W.j := NumberFieldExtension_2.affine_height_nonneg_2 _
    exact NumberFieldExtension_2.explicit_growth_bound N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk log_height_linear_family h2 h_loc_7060

theorem modular_conclusion_of_bound (hA : elliptic_torsion_condition_1) (hIE : real_scale_for_approximation_and_curve_height) : number_field_weierstrass_condition := by
  intro A B hA1 K _ _ hU W _ N commute_adjoin_of_commute_pow hs
  exact hA A B approximation_constant curve_height_constant hA1 (by unfold approximation_constant; exact one_le_pow₀ (by norm_num)) (by unfold curve_height_constant; norm_num) hIE
    K hU W N commute_adjoin_of_commute_pow hs

end residue_matrix_condition_6.SemilinearNormComparison.WeierstrassArithmetic_1

namespace residue_matrix_condition_6.SemilinearNormComparison

theorem modular_matrix_condition_holds : residue_matrix_condition_6.elliptic_height_condition_3 :=
  WeierstrassArithmetic_1.weierstrass_estimate_of_dedekind residue_matrix_condition_6.G.automorphic_forms_property
    (WeierstrassArithmetic_1.dedekind_condition_of_dimension residue_matrix_condition_6.F.weierstrass_field_property_holds residue_matrix_condition_6.G.number_field_place_property residue_matrix_condition_6.G.height_one_field_condition residue_matrix_condition_6.F.dedekind_weierstrass_condition_holds_6
      (residue_matrix_condition_6.GeometricAuxiliaryHypotheses.weierstrass_condition_of_filtration residue_matrix_condition_6.F.joint_observable_filtration_1))

theorem modular_matrix_bound_7 : residue_matrix_condition_6.elliptic_torsion_condition_1 := WeierstrassArithmetic_1.modular_bound_of_weierstrass_estimate modular_matrix_condition_holds

theorem modular_matrix_weierstrass_condition : residue_matrix_condition_6.number_field_weierstrass_condition := WeierstrassArithmetic_1.modular_conclusion_of_bound modular_matrix_bound_7 residue_matrix_condition_6.GeometricAuxiliaryHypotheses.modular_curve_arithmetic

end residue_matrix_condition_6.SemilinearNormComparison

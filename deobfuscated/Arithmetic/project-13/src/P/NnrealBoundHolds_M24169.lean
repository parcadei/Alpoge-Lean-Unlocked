import P.ResidueLiftingOfMeasureAndPrimeResidue_M64945
import P.ExistsThresholdForLogBound_M45441
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.PairingSingletonEqIntegral_M11882
import P.ExistsBoundedLocalIdealExpansion_M19127

open scoped NNReal BigOperators
namespace w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.Top
open w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.IntegralZeroSetBounds Ari_102 Ari_102.number_field_zeta_condition MetricCone

theorem nnreal_bound_holds : residue_class_of_measure_and_prime_residue := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP h_loc_24806
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem nnreal_estimate_holds : prime_place_of_arithmetic_prime_and_residue := by
  intro _ _ _ h_loc_22387 A d n S I Φ a a' μ hΦ ha ha' hμ h_le_2407 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have nat_matrix_to_real : 0 ≤ S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have trace_bound_of_entry_bounds : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have h_le_3993 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m exists_map_of_commuting_action ly hD hρ h_loc_21879 _ _ _
    have hD0 := d.degree_nonneg_of_rank_zero exists_map_of_commuting_action
    simp only [pow_zero, one_mul] at hρ h_loc_21879
    have low : S.wit_100 y := ⟨exists_map_of_commuting_action, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := matrix_norm_nonneg y.exists_maximal_ideal_of_valuation
    have h2 : 0 ≤ a' * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m exists_map_of_commuting_action ly hD hρ h_loc_21879 hsym he hm
    have hD0 := d.degree_nonneg_of_rank_zero exists_map_of_commuting_action
    have h_le_7878 : ρ ≤ S.ThetaAdditionLaw := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_2977 : 2 ^ j * (2 * ρ) ≤ S.ThetaAdditionLaw := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h_loc_21879
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.prime_density_constant := mul_nonneg (Nat.cast_nonneg j) h_le_2407
    have h_loc_1639 : D + 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ S.auxiliary_matrix_minor := by nlinarith
    have low : S.wit_100 y := ⟨exists_map_of_commuting_action, ly.mono h_le_7878, by linarith⟩
    have log_terms_le_fractional_powers : m + 2 * S.prime_density_constant < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, h_loc_15015⟩ := h_loc_22387 S I y e m low hsym he log_terms_le_fractional_powers
    have fg : A.type_a_weight_parity_condition (g • y) := exists_map_of_commuting_action.aeval_preserves_congruence g
    have eta_100 : weighted_atlas_transform.is_bounded_integral_filtration (g • y) S.ThetaAdditionLaw := RealScaleEstimates.bounded_filtration_permute (ly.mono h_le_7878) g
    have h_loc_2805 : weighted_atlas_transform.is_bounded_integral_filtration (g • y) ρ := RealScaleEstimates.bounded_filtration_permute ly g
    have Dg : d.D (g • y) = d.D y := d.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    have h_loc_3840 : S.wit_100 (g • y) := ⟨fg, eta_100, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low h_loc_3840
    have hi := hΦ.inv g y hoff low
    have finite_of_separating_valuations : A.type_a_weight_parity_condition (y ⊞₂ g • y) := exists_map_of_commuting_action.box fg
    have mem_span_bounded_kernel_vectors : weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box h_loc_2805
    have height_bound_scaled_monomial := RealScaleEstimates.complexity_sum_le_1 d c0 S.hA.box S.one_le exists_map_of_commuting_action fg (ly.mono h_le_7878) eta_100
    have ReductionBounds : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2 := by linarith
    have h_loc_24526 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) + 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) ≤
        S.auxiliary_matrix_minor := by linarith
    have lie_bracket_eq_zero_of_ne : 0 ≤ 2 * e + S.trdeg_of_independent_coordinate_polynomials := by linarith
    have galois_measure_condition_3 : m + S.prime_density_constant + 2 * (j : ℝ) * S.prime_density_constant < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) (2 * e + S.trdeg_of_independent_coordinate_polynomials)
        (m + S.prime_density_constant)
      finite_of_separating_valuations mem_span_bounded_kernel_vectors ReductionBounds h_le_2977 h_loc_24526 h_loc_15015 lie_bracket_eq_zero_of_ne galois_measure_condition_3
    have tangent_size_one_of_height_axioms : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have tan_101 : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have h_le_5982 : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha tangent_size_one_of_height_axioms
    have exc_101 : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with h_arg_14208
    set s := Real.sqrt 2 with hs
    set Y := isi_100 y.exists_maximal_ideal_of_valuation with h_loc_21456
    set Z := isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation with h_arg_7554
    have hY : 0 ≤ Y := matrix_norm_nonneg _
    have h_loc_20011 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.trdeg_of_independent_coordinate_polynomials := by linarith
    have mul_106 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.trdeg_of_independent_coordinate_polynomials)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_loc_20011
    have scaled_product_le_scaled_sq : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_3993 hY) ha'
    have connected_invariant_open_comparison : t * (4 * e + S.trdeg_of_independent_coordinate_polynomials) ≤ a * (4 * e + S.trdeg_of_independent_coordinate_polynomials) := mul_le_mul_of_nonneg_right h_le_5982 hc
    have card_orthogonal_set_le : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.trdeg_of_independent_coordinate_polynomials) := mul_nonneg (by linarith) (by linarith)
    have differential_generating_system_seven : 0 ≤ a' * Y := mul_nonneg ha' hY
    have differential_generating_system_2 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.trdeg_of_independent_coordinate_polynomials) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.Top

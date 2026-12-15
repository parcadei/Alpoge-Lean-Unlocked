import P.FinsetBoundOfMeromorphicValuation_M87571
import P.ExistsThresholdForLogBound_M45441
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.PairingSingletonEqIntegral_M11882
import P.ExistsBoundedLocalIdealExpansion_M19127

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeConfigurations
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

theorem finite_set_weight_bound : residue_distribution_condition_2 := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP h_loc_24806
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem prime_condition_of_meromorphic (hR : meromorphic_valuation_condition_2.modular_matrix_and_residue_cover_conditions) : prime_residue_hypothesis_8 := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ h_le_2407 j
  have c0 : 0 ≤ S.combined_degree_bound_4 := S.uniform_box_bounds_1.nonneg
  have nat_matrix_to_real : 0 ≤ S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2 := by positivity
  have trace_bound_of_entry_bounds : 0 ≤ S.residue_constant_2 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h_le_3993 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m exists_map_of_commuting_action ly hD hρ h_loc_21879 _ _ _
    simp only [pow_zero, one_mul] at hρ h_loc_21879
    have h1 := hΦ.le y ⟨exists_map_of_commuting_action, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg ha' (matrix_norm_nonneg _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m exists_map_of_commuting_action ly hD hρ h_loc_21879 hsym he hm
    have hD0 := d.degree_nonneg_of_rank_zero exists_map_of_commuting_action
    have h_le_7878 : ρ ≤ S.unimodular_lift_bound_2 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_2977 : 2 ^ j * (2 * ρ) ≤ S.unimodular_lift_bound_2 := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at h_loc_21879
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.residue_scale := mul_nonneg (Nat.cast_nonneg j) h_le_2407
    have h_loc_1639 : D + 2 * S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ S.height_error_term := by nlinarith
    have low : S.ArithmeticComplexityBounds y := ⟨exists_map_of_commuting_action, ly.mono h_le_7878, by linarith⟩
    obtain ⟨g, hoff, hnorm, h_loc_15015⟩ := finset_bound_of_meromorphic_valuation hR S I y e m low hsym he (by linarith)
    have fg : A.type_a_weight_parity_condition (g • y) := exists_map_of_commuting_action.aeval_preserves_congruence g
    have eta_100 : weighted_atlas_transform.is_bounded_integral_filtration (g • y) S.unimodular_lift_bound_2 := RealScaleEstimates.bounded_filtration_permute (ly.mono h_le_7878) g
    have Dg : d.D (g • y) = d.D y := d.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    have h_loc_3840 : S.ArithmeticComplexityBounds (g • y) := ⟨fg, eta_100, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low h_loc_3840
    have hi := hΦ.inv g y hoff low
    have mem_span_bounded_kernel_vectors : weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (RealScaleEstimates.bounded_filtration_permute ly g)
    have height_bound_scaled_monomial := RealScaleEstimates.complexity_sum_le_1 d c0 S.uniform_box_bounds_1.box S.le_floor_1 exists_map_of_commuting_action fg (ly.mono
        h_le_7878) eta_100
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2) (2 *
        e + S.residue_constant_2)
      (m + S.residue_scale) (exists_map_of_commuting_action.box fg) mem_span_bounded_kernel_vectors (by linarith) h_le_2977 (by linarith) h_loc_15015 (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have h_le_5982 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have exc_101 : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := isi_100 y.exists_maximal_ideal_of_valuation
    set Z := isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation
    have hY : 0 ≤ Y := matrix_norm_nonneg _
    have h_loc_20011 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.residue_constant_2 := by linarith
    have mul_106 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.residue_constant_2)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_loc_20011
    have scaled_product_le_scaled_sq : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_3993 hY) ha'
    have connected_invariant_open_comparison : t * (4 * e + S.residue_constant_2) ≤ a * (4 * e + S.residue_constant_2) :=
        mul_le_mul_of_nonneg_right h_le_5982 hc
    have differential_generating_system_2 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.residue_constant_2) := by positivity
    nlinarith

end ExplicitBounds_1.PrimeConfigurations

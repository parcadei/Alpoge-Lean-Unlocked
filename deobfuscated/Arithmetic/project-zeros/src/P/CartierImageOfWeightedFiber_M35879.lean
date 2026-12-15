module

public import P.ConstantSquareCornerBounds_M88703
public import P.SeparatedScaleBounds_M23067
import P.HeightScalarAction_M67432
import P.ExistsWeightApproximation_M67128
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.ExistsMaximalIdealOfValuation_M89781
import P.FinitePolynomialSystemEstimate_M26091
import P.GeneratedSublatticeOfWeightParity_M54562

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

variable {Γ : Type} [Fintype Γ]

theorem cartier_image_of_weighted_fiber (y : Inv_100 w Γ) (X₀ : characteristic_locus → Γ) (h_le_5730 : siegel_uniformization_1 X₀) {R D o : ℝ}
    (h : w.WeightedFiberEstimate (y.Y X₀) R D o) : cartier_image_condition y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := siegel_uniformization_1.conj h_le_5730 hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ h_le_5730]
  refine ⟨g • u, IsRat.g w.exists_bihomogeneous_coordinates hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem cartier_family_bound {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → Inv_100 w Γ} {R D o : ℝ} (h : ∀ v, cartier_image_condition (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : characteristic_locus → Γ) (h_le_5730 : siegel_uniformization_1 X₀) :
    ∃ (dou_100 : Fin k → w.A.M.F) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R₀),
      (∀ v, w.A.type_a_weight_parity_condition (dou_100 v)) ∧ (∀ v, w.d.D (dou_100 v) ≤ t * D) ∧
      (∀ v, dist (dou_100 v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, lattice_point_condition ν pt →
        cartier_image_condition (has_100 hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((tra_117 hν dou_100 R₀ hz).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have exc_101 : (0 : ℝ) < t := lt_of_lt_of_le one_pos mem_base_of_mem_dvr_localizations
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos matrix_comparison_of_local_data exc_101
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ h_le_5730
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have h_loc_7742 : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.type_a_weight_parity_condition y' ∧ scale_radius_condition_1 y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := PrimeMeasure_9.exists_parity_approximation_1 w.exists_bihomogeneous_coordinates ((hu v).smul w.exists_bihomogeneous_coordinates t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose dou_100 hfin h_loc_2841 hD hdu h_loc_21451 using hr
  have outside_exceptional_primes : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R₀ := by
    intro v
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h_loc_2841 v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← dot_product_singleton_words]
      exact (dou_100 v).anti (by linarith)
    · apply ad_cube_apply_eq_ad_apply
      push_cast
      linarith
  have h_le_3629 : ∀ v, (dou_100 v).prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0) = dou_100 v := by
    intro v
    obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h_loc_2841 v
    apply Mri_100.ext
    funext a
    rw [Mri_100.truncated_filtration_step]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← dot_product_singleton_words]
      exact (dou_100 v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply ad_cube_apply_eq_ad_apply
      push_cast at h2
      linarith
  have h_lt_573 : ∀ v, dist (dou_100 v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (dou_100 v) (t • (z v).Y X₀) ≤ dist (dou_100 v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [Ari_102.MetricCone.dist_smul_smul]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have h_le_2 : ∀ v, dist (dou_100 v) (weighted_atlas_transform.filtration_eq_self_of_bounded R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R₀ x) ≤ 1 := by
      have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (dou_100 v) (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) ≤ dist (dou_100 v) x := by
      calc dist (dou_100 v) (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) = dist ((dou_100 v).prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) := by
            rw [h_le_3629 v]
        _ ≤ dist (dou_100 v) x := by simpa using (Mri_100.lipschitz_scaled_projection (R₀ : ℝ≥0)).dist_le_mul (dou_100 v) x
    calc dist (dou_100 v) (weighted_atlas_transform.filtration_eq_self_of_bounded R₀ x) ≤ dist (dou_100 v) (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) + dist (x.prime_weight_bound_of_uniform_estimate (R₀ : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (h_lt_573 v)) e1
      _ = t * o + 3 := by ring
  refine ⟨dou_100, outside_exceptional_primes, hfin, hD, fun v => (h_lt_573 v).trans (by linarith), fun pt exists_ad_nilpotent_eigenvector_of_row_pairings => ?_⟩
  obtain ⟨hg, hoff⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have h_loc_8203 : ∀ v, projective_point_matrix (ν v) 0 0 * pt.1 + projective_point_matrix (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [projective_point_matrix] at h'
    linarith
  set E := tra_117 hν dou_100 R₀ outside_exceptional_primes with hE
  have h_ne_29 : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin pt) :=
    coprime_pair_unimodular_family (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) hcop h_loc_8203 dou_100 R₀ outside_exceptional_primes
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := h_ne_29.1
  have hF : E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) = E.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) := weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E h_ne_29
  have h_ne_138 : w.A.type_a_weight_parity_condition (E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact DenseRationalPlaceSystem.weight_parity_transform E hfin _
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R₀ := exists_weight_approximation _ _ _ dou_100 R₀ outside_exceptional_primes
  have h_le_5518 : filtration_level_condition (E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← h_loc_4634]
    exact filtration_level_of_bounded_integral (weighted_atlas_transform.Data_1.integral_filtration_at_infty E tan_101)
  have h_loc_9553 : |(E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E tan_101]
    calc |∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(E.z v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := h_loc_21451 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have h_mem_1479 : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have log_height_rat_cast_le_1 := (IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates h_ne_138 h_le_5518).smul w.exists_bihomogeneous_coordinates ξ
  apply cartier_image_of_weighted_fiber _ X₀ h_le_5730
  refine ⟨ξ • (E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation, log_height_rat_cast_le_1.mono ?_ ?_, ?_⟩
  · rw [h_mem_1479]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).mul_volume_ball_le_lintegral_of_circle_average|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr prime_condition_of_integral_matrix.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [h_mem_1479, div_eq_inv_mul]
  · show dist (ξ • (E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation)
      (ξ • ((wei_102 hν t R₀ z X₀).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation) ≤ o + 10 / t
    rw [Ari_102.MetricCone.dist_smul_smul]
    have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist E (wei_102 hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) tan_101
    have has_deriv_at_linear_mul_difference : ∑ v, dist (E.z v) ((wei_102 hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => h_le_2 v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlo_173 := Mri_100.dist_normalize_le_of_zero hm (E.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((wei_102 hν t R₀ z X₀).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have abv_100 : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [h_mem_1479]
          exact mul_le_mul_of_nonneg_left (hlo_173.trans (exists_normalized_moment_derivative.trans has_deriv_at_linear_mul_difference)) (inv_nonneg.mpr prime_condition_of_integral_matrix.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end FiniteIndexData

end ExtendedRiemannHypothesis_1

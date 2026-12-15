import P.SmoothHomogeneousFamily_M18426
import P.ExistsThresholdForLogBound_M45441
import P.ScalarRetractionFamily_M61577
import P.ExistsTensorPowerBoundOfMonotone_M58324

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def finite_prime_specialization_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (y y' : A.M.F), S.ArithmeticComplexityBounds y → S.ArithmeticComplexityBounds y' →
    S.prime_interval_estimate S.residue_scale fun P => A.homogeneous_gradient_estimate P y y' ≤ S.η ∧
      dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ≤ S.residue_constant_2 ∧
      dist y y' ≤ dist (A.map_105 P y) (A.map_105 P y') + S.residue_constant_2 ∧
      matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P y') ≤ matrix_family_bilinear_form y y' + S.residue_constant_2 ^ 2 / 2

theorem residue_specialization_bilinear_bound : finite_prime_specialization_condition := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨exists_map_of_commuting_action, ly, hlo_117⟩ := hy
  obtain ⟨h_loc_5030, h_arg_12282, h_loc_16226⟩ := hy'
  set B : Finset Nat.Primes := S.finite_place_sum_bound.filter fun P => S.η < A.homogeneous_gradient_estimate P y y'
  have hsum := scale_lift_block_sum_laws.degree_sum_prime_correction d S.uniform_box_bounds_1 S.le_floor_1 exists_map_of_commuting_action h_loc_5030 ly h_arg_12282 B
  have hD0 := d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box h_loc_5030)
  have hη := S.inv_sq_pos
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.homogeneous_gradient_estimate P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := prime_interval_estimate.half_le_log_prime P.2
    nlinarith
  refine ⟨B, ?_, fun P hP h_loc_24806 => ?_⟩
  · unfold PrimeCutoffData.residue_scale
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.homogeneous_gradient_estimate P y y' ≤ S.η := not_lt.1 fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.gradient_square_bound one_pos exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 ly) (scale_radius_one_iff.2 h_arg_12282) P
  have c0 := DenseRationalPlaceSystem.scale_expression_nonneg P y y'
  have h_le_3226 : 0 ≤ 8 * (S.unimodular_lift_bound_2 : ℝ) * S.η := by positivity
  have trace_bound_of_entry_bounds : S.residue_constant_2 ^ 2 = 8 * (S.unimodular_lift_bound_2 : ℝ) * S.η := Real.sq_sqrt h_le_3226
  have h_le_5602 : 0 ≤ S.residue_constant_2 := Real.sqrt_nonneg _
  have key : 8 * (S.unimodular_lift_bound_2 : ℝ) * A.homogeneous_gradient_estimate P y y' ≤ 8 * (S.unimodular_lift_bound_2 : ℝ) * S.η := by gcongr
  simp only [MetricCone.matrix_family_bilinear_form, DenseRationalPlaceSystem.integrality_test_map_residue] at h2
  have d0 := dist_nonneg (x := A.map_105 P y) (y := A.map_105 P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.map_105 P y) (A.map_105 P y') ^ 2 + S.residue_constant_2 ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 h_le_5602]
  · simp only [MetricCone.matrix_family_bilinear_form, DenseRationalPlaceSystem.integrality_test_map_residue]
    nlinarith

end ExplicitBounds_1.meromorphic_valuation_condition_2

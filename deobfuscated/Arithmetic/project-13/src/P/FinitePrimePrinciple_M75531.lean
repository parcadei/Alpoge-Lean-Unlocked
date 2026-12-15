import P.PrimeResidueOfResidueMeasure_M44110
import P.ExistsThresholdForLogBound_M45441
import P.ScalarRetractionFamily_M61577
import P.ExistsTensorPowerBoundOfMonotone_M58324

open scoped NNReal BigOperators
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.HeightTransfer_1
open w_arith.E w_arith.E.SubmoduleLimitModel Ari_102 Ari_102.number_field_zeta_condition MetricCone

theorem transfer : HeightTransfer_1 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
  obtain ⟨h_loc_5030, h_arg_12282, h_loc_11471⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.homogeneous_gradient_estimate P y y' with hB
  have hsum := Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws.degree_sum_prime_correction d S.hA S.one_le exists_map_of_commuting_action h_loc_5030 ly h_arg_12282 B
  have hD0 := d.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box h_loc_5030)
  have hη := S.inv_sq_pos
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.homogeneous_gradient_estimate P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := Ari_102.number_field_zeta_condition.prime_interval_estimate.half_le_log_prime P.2
    nlinarith
  refine ⟨B, ?_, fun P hP h_loc_24806 => ?_⟩
  · unfold ThresholdIndexedPath.prime_density_constant
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.homogeneous_gradient_estimate P y y' ≤ S.η := not_lt.1 fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := scale_radius_one_iff.2 ly
    have h_measurable := scale_radius_one_iff.2 h_arg_12282
    obtain ⟨h1, h2⟩ := d.gradient_square_bound one_pos exists_map_of_commuting_action h_loc_5030 my h_measurable P
    have c0 := DenseRationalPlaceSystem.scale_expression_nonneg P y y'
    have hlo_118 : (0 : ℝ) ≤ S.ThetaAdditionLaw := Nat.cast_nonneg _
    have h_le_3226 : 0 ≤ 8 * (S.ThetaAdditionLaw : ℝ) * S.η := by positivity
    have trace_bound_of_entry_bounds : S.trdeg_of_independent_coordinate_polynomials ^ 2 = 8 * (S.ThetaAdditionLaw : ℝ) * S.η := Real.sq_sqrt h_le_3226
    have h_le_5602 : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
    have key : 8 * (S.ThetaAdditionLaw : ℝ) * A.homogeneous_gradient_estimate P y y' ≤ 8 * (S.ThetaAdditionLaw : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [MetricCone.matrix_family_bilinear_form, DenseRationalPlaceSystem.integrality_test_map_residue] at h2'
    have d0 := dist_nonneg (x := A.map_105 P y) (y := A.map_105 P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y')
          = √(dist (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.ThetaAdditionLaw : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.trdeg_of_independent_coordinate_polynomials := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.map_105 P y) (A.map_105 P y') ^ 2 + S.trdeg_of_independent_coordinate_polynomials ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 h_le_5602]
    · nlinarith

theorem finite_prime_principle : height_transfer_of_residue_measure := fun _ _ => transfer

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.HeightTransfer_1

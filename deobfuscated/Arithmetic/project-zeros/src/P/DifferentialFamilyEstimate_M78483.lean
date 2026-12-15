module

public import P.LogSquareGaloisBound_M53181
public import P.IntervalIntegrableWeightedExtrapolatio_M51484
public import P.EventuallyLogPlaceSumBound_M89128
public import P.DifferentialMembershipIff_M53512
public import P.SqrtLeMulSqrt_M62570
public import P.AuxiliaryBoundOfInduction_M35487
public import P.ExistsThresholdsForAuxiliaryResidueBou_M69938
public import P.FiltrationPolynomialData_M89410

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.differential_family_estimate (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) (hR : galois_number_field_condition_5 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * ∑ b, (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b) ≤
        GeneratedFunctionAlgebra.D - R.r' * Real.log Q * GeneratedFunctionAlgebra.a₀ * ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) +
          Real.log Q / 2 * GeneratedFunctionAlgebra.a₀ * (∑ ν : Fin GeneratedFunctionAlgebra.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ / (3 * Real.sqrt GeneratedFunctionAlgebra.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := AuxiliaryParameterBounds.differential_membership_iff hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := AuxiliaryParameterBounds.auxiliary_bound_of_induction hH β₀ A a K₀ Q cH
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hC⟩ := AuxiliaryParameterBounds.exists_thresholds_for_auxiliary_residue_bounds hH β₀ A a K₀ Q cH
  obtain ⟨integer_ring_criterion_of_saturation, hF⟩ := AuxiliaryParameterBounds.filtration_polynomial_data hH β₀ A a K₀ Q cH
  obtain ⟨curve_point_bound_of_auxiliary_bounds, hN⟩ := AuxiliaryParameterBounds.primitive_element_lower_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨valuation_extension_of_approximation, hP⟩ := AuxiliaryParameterBounds.exists_generated_algebra_threshold_1 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation)) (max (max curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation) 1), fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  simp only [max_le_iff] at h_arg_5637
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, abv_100⟩, h7⟩ := h_arg_5637
  obtain ⟨x1, hx1⟩ := hW h_arg_5990 h1 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨deformed_anticommutator, hx2⟩ := hG h_arg_5990 h2 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨cubic_parameter_bound, hx3⟩ := hC h_arg_5990 h3 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨delta_le_initial_mul_pow_two, h_le_4468⟩ := hF h_arg_5990 h4 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨differential_criterion_of_chordal_bounds, h_loc_6051⟩ := hN h_arg_5990 h5 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨index_le_threshold, h_le_2389⟩ := hP h_arg_5990 abv_100 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨scaled_height_le_dyadic_bound, h_loc_24808⟩ := AuxiliaryParameterBounds.eventually_log_place_sum_bound (L := L) β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B
  obtain ⟨scaled_sq_le_base_constant, h_le_3716⟩ := AuxiliaryParameterBounds.eventually_auxiliary_power_bound (L := L) (EquivariantResidueModel.exists_radial_contraction_constant (L := L)).choose β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B
  refine ⟨max (max (max x1 deformed_anticommutator) (max cubic_parameter_bound delta_le_initial_mul_pow_two)) (max (max differential_criterion_of_chordal_bounds index_le_threshold) (max (max scaled_height_le_dyadic_bound scaled_sq_le_base_constant) ((99 + 18 * Real.log Q) ^ 2))),
    fun GeneratedFunctionAlgebra R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_loc_3325, h_mem_288⟩, h_loc_11703, h_arg_2333⟩, ⟨h_arg_8431, h_loc_19193⟩, ⟨h_arg_5549, h_loc_22522⟩, h_arg_2370⟩ := hx
  obtain ⟨v, wed_100, h_loc_6259⟩ := hx2 GeneratedFunctionAlgebra R h_mem_288
  obtain ⟨X, SiegelGeometryCoreHypotheses, h_le_664⟩ := R.generated_coordinate_estimate
  obtain ⟨mem_bot_of_is_algebraic, hgq⟩ := h_loc_6259 X SiegelGeometryCoreHypotheses h_le_664
  obtain ⟨hcc, h_loc_4405⟩ := hx3 GeneratedFunctionAlgebra R h_loc_11703 v wed_100 X SiegelGeometryCoreHypotheses h_le_664
  obtain ⟨hm1, par_101, thr_100, h_le_1907, hn1, -⟩ := h_loc_6051 GeneratedFunctionAlgebra R h_arg_8431 X SiegelGeometryCoreHypotheses h_le_664
  obtain ⟨yp, shi_101, y2, ⟨hyp, h_loc_808, h_arg_4822⟩, ⟨hyA, h_arg_3201, h_arg_6709⟩, ⟨hy2, h_loc_8562, h_arg_1982⟩⟩ := hx1 GeneratedFunctionAlgebra R h_loc_3325 X SiegelGeometryCoreHypotheses h_le_664
  exact GaloisAction_6.log_square_galois_bound GeneratedFunctionAlgebra R h7 h_arg_2370 (h_le_3716 GeneratedFunctionAlgebra R h_loc_22522) (h_loc_24808 GeneratedFunctionAlgebra R h_arg_5549) R.exists_place_log_weight_eq R.interval_log_integral_left
    v X SiegelGeometryCoreHypotheses mem_bot_of_is_algebraic hgq hcc h_loc_4405 (h_le_4468 GeneratedFunctionAlgebra R h_arg_2333 X SiegelGeometryCoreHypotheses h_le_664) hm1 par_101 thr_100 (h_le_1907 v wed_100) hn1 (h_le_2389 GeneratedFunctionAlgebra R h_loc_19193 v wed_100 X SiegelGeometryCoreHypotheses h_le_664)
    yp shi_101 y2 hyp h_loc_808 h_arg_4822 hyA h_arg_3201 h_arg_6709 hy2 h_loc_8562 h_arg_1982

theorem AuxiliaryParameterBounds.log_modulus_lower_bound {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (hlo : 1 ≤ GeneratedFunctionAlgebra.sc.lo) :
    Real.log GeneratedFunctionAlgebra.q - GeneratedFunctionAlgebra.sc.n * Real.log R.q₀ - 3 * Real.log GeneratedFunctionAlgebra.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.q_prime.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have hle_130 : (0 : ℝ) < GeneratedFunctionAlgebra.sc.lo := by linarith
  have hq : (0 : ℝ) < GeneratedFunctionAlgebra.q := by
    haveI := GeneratedFunctionAlgebra.modulus_ne_zero
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.q_lt_scale_product.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end ExtendedRiemannHypothesis_1

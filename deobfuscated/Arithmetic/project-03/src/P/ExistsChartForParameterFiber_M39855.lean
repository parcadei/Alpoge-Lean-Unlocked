module
public import P.FiniteConditionOfCore_M20197
public import P.ValuationConditionOfPrimeWindow_M90689
public import P.TeichmullerPolynomialVanishes_M08724
public import P.RegularValuationLift_M09498

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K]
  [CharP K p] [CommRing A] [Algebra (prime_poly_ring p k) A] {σ : ValuativeRankOneBounds} {x : σ.ChartCoefficientIndex → prime_poly_ring p k}
  {M : LocalReductionData p k K A} {z : A}

namespace ValuativeRankOneBounds

abbrev witt_to_projective_point {ι : Type} (x : ι → prime_poly_ring p k) : ι → k := fun l => prime_polynomial_eval (x l)

def chart_coordinate_value (x : σ.ChartCoefficientIndex → prime_poly_ring p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (section_polynomial x (σ.s a.1 a.2))

structure AdaptedPolynomialRoot (x : σ.ChartCoefficientIndex → prime_poly_ring p k) (M : LocalReductionData p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (padic_auxiliary_polynomial_1 x) = 0
  finite_condition_of_core : PolynomialValueReconstruction (witt_to_projective_point x) M.exists_valuation_adapted_coordinates (M.red z)

omit [IsAlgClosed k] in
theorem reduce_hypersurface_presentation (x : σ.ChartCoefficientIndex → prime_poly_ring p k) (c : σ.Γ) :
    polynomial_condition_of_prime_lift (exists_local_hypersurface_presentation x c) = exists_local_hypersurface_presentation (witt_to_projective_point x) c := (hypersurface_map_eq prime_polynomial_eval x c).symm

omit [IsAlgClosed k] in
theorem project_auxiliary_polynomial_transform (x : σ.ChartCoefficientIndex → prime_poly_ring p k) (c : σ.Γ) (s : σ.FilteredRationalSection) :
    polynomial_condition_of_prime_lift (auxiliary_variable_polynomial_transform x c s) = auxiliary_variable_polynomial_transform (witt_to_projective_point x) c s := (map_auxiliary_transform prime_polynomial_eval x c s).symm

omit [IsAlgClosed k] [CharP K p] [Mie_100 k K] in
private theorem reduce_section_eval (c : σ.Γ) (j : Fin 3) :
    M.red (chart_coordinate_value x M.coord z (c, j)) =
      aevalAeval M.exists_valuation_adapted_coordinates (M.red z) (section_polynomial (witt_to_projective_point x) (σ.s c j)) := by
  rw [chart_coordinate_value, M.red_aeval_aeval, project_auxiliary_polynomial_transform]

omit [IsAlgClosed k] [CharP K p] [Mie_100 k K] in
private theorem red_aeval_section_polynomial (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c)) =
      aevalAeval M.exists_valuation_adapted_coordinates (M.red z) (σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c) := by
  have e1 : (fun c => (exists_local_hypersurface_presentation x c).map (mapRingHom prime_polynomial_eval)) = exists_local_hypersurface_presentation (witt_to_projective_point x) :=
    funext fun c => (hypersurface_map_eq prime_polynomial_eval x c).symm
  have e2 : (fun s => (section_polynomial x s).map (mapRingHom prime_polynomial_eval)) = section_polynomial (witt_to_projective_point x) :=
    funext fun s => (map_auxiliary_transform prime_polynomial_eval x σ.subfield_degree_condition_holds_1 s).symm
  rw [M.red_aeval_aeval, polynomial_condition_of_prime_lift, ← bivariate_polynomial_map, e1, e2]

private theorem mul_eq_of_common_factor {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [Mie_100 k K] in
theorem Core.exists_adapted_polynomial_root (h : Core x) {ξ υ : K} (hA : PolynomialValueReconstruction (witt_to_projective_point x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (prime_poly_ring p k) A) (M : LocalReductionData p k K A) (z : A),
      M.exists_valuation_adapted_coordinates = ξ ∧ M.red z = υ ∧ AdaptedPolynomialRoot x M z := by
  obtain ⟨mat_106, -, hy⟩ := hA.toPolynomialReconstructionConditions.polynomial_data_of_core.presentation_derivative_ne_zero
  have e := reduce_hypersurface_presentation x σ.subfield_degree_condition_holds_1
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := local_reduction_polynomial_relation (G := padic_auxiliary_polynomial_1 x) (x := ξ) (y := υ)
    (by rw [e]; exact mat_106.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace AdaptedPolynomialRoot

variable (h : AdaptedPolynomialRoot x M z)
include h

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem valuation_growth_of_transcendental : valuation_tuple_condition k M.exists_valuation_adapted_coordinates :=
  h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.presentation_derivative_ne_zero.2.1

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem reduction_coordinate_ne_zero (c : σ.Γ) : M.red (chart_coordinate_value x M.coord z (c, 0)) ≠ 0 := by
  rw [reduce_section_eval]
  intro e
  apply h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.ne_zero c
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem is_unit_section_denominator (c : σ.Γ) : IsUnit (chart_coordinate_value x M.coord z (c, 0)) :=
  M.is_unit_of_red_ne_zero _ (h.reduction_coordinate_ne_zero c)

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem reduce_bivariate_eval (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c)) := by
  refine M.is_unit_of_red_ne_zero _ ?_
  rw [red_aeval_section_polynomial]
  intro e
  apply (h.finite_condition_of_core.toPolynomialReconstructionConditions.exists_chart_for_parameter_fiber c).eval_triple_ne_zero_of_smooth
  rw [← h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.chart_coordinate_eval_1 c, bivariate_polynomial_value, bivariate_eval_term, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem section_polynomial_evaluation_relation (c : σ.Γ) (j : Fin 3) :
    chart_coordinate_value x M.coord z (c, j) * Ring.inverse (chart_coordinate_value x M.coord z (c, 0)) *
      aevalAeval M.coord z (section_polynomial x (σ.s c 0)) = aevalAeval M.coord z (section_polynomial x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (section_polynomial x (σ.s c 0)) = chart_coordinate_value x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.is_unit_section_denominator c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem reduced_chart_coordinate_ratio (c : σ.Γ) (j : Fin 3) :
    M.red (chart_coordinate_value x M.coord z (c, j) * Ring.inverse (chart_coordinate_value x M.coord z (c, 0))) =
      σ.chart_coordinate M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c j /
        σ.chart_coordinate M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c 0 := by
  have hy := h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.presentation_derivative_ne_zero.2.2
  rw [map_mul, M.reduction_ring_inverse, reduce_section_eval, reduce_section_eval, ← div_eq_mul_inv]
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def exists_chart_for_parameter_fiber (h : AdaptedPolynomialRoot x M z) (c : σ.Γ) : BivariatePolynomialData M (chart_coordinate_value x M.coord z) where
  x := chart_coordinate_value x M.coord z (c, 1) * Ring.inverse (chart_coordinate_value x M.coord z (c, 0))
  y := chart_coordinate_value x M.coord z (c, 2) * Ring.inverse (chart_coordinate_value x M.coord z (c, 0))
  s := chart_coordinate_value x M.coord z (c, 0)
  G := exists_local_hypersurface_presentation x c
  Q a := auxiliary_variable_polynomial_transform x c (σ.s a.1 a.2) * chart_bivariate_polynomial x c
  N := 4 * σ.eight_times_genus_sub_one + 1
  monic := local_presentation_monic x c
  aeval_eq_zero := (h.core.section_coordinate_relation h.aeval_eq_zero (h.section_polynomial_evaluation_relation c 1) (h.section_polynomial_evaluation_relation c 2)
    (h.is_unit_section_denominator c) (h.reduce_bivariate_eval c)).1
  standard_monomial_mem_2 := Submodule.subset_span ⟨(c, 0), rfl⟩
  normalized_mem_span := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.is_unit_section_denominator c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  prime_polynomial_ne_zero_eq := h.reduction_coordinate_ne_zero c
  filtered_section_mul_derivative := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.section_coordinate_relation h.aeval_eq_zero (h.section_polynomial_evaluation_relation c 1)
      (h.section_polynomial_evaluation_relation c 2) (h.is_unit_section_denominator c) (h.reduce_bivariate_eval c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.weight_eq_four] at ha hs
    rw [map_mul]
    exact mul_eq_of_common_factor ha hs hU
  adjoin_eq_top_of_consecutive_orders := by
    rw [h.reduced_chart_coordinate_ratio c 1, h.reduced_chart_coordinate_ratio c 2]
    exact (h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.energy_gap_le_perturbed_norm_sq c).adjoin_eq_top_of_consecutive_orders
  valuation_growth_of_transcendental := by
    rw [h.reduced_chart_coordinate_ratio c 1]
    exact h.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.valuation_growth_of_transcendental c

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem chart_polynomial_eq_local_equation (c : σ.Γ) : (h.exists_chart_for_parameter_fiber c).G = exists_local_hypersurface_presentation x c := rfl

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem reduction_chart_x (c : σ.Γ) : M.red (h.exists_chart_for_parameter_fiber c).x =
    σ.x_coord M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c :=
  h.reduced_chart_coordinate_ratio c 1

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem reduction_chart_y (c : σ.Γ) : M.red (h.exists_chart_for_parameter_fiber c).y =
    σ.affine_y M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c :=
  h.reduced_chart_coordinate_ratio c 2

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem chart_coordinates_eq_1 : (h.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).x = M.coord ∧ (h.exists_chart_for_parameter_fiber σ.subfield_degree_condition_holds_1).y = z := by
  have ev : ∀ {B B' : (prime_poly_ring p k)[X][Y]}, padic_auxiliary_polynomial_1 x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.is_unit_section_denominator σ.subfield_degree_condition_holds_1
  have e1 := ev h.core.dvd_specialization_sub_const_mul
  have e2 := ev h.core.invariant_siegel_family_mod
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 1)) *
      Ring.inverse (aevalAeval M.coord z (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0))) hu, mul_one]
  · show aevalAeval M.coord z (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 2)) *
      Ring.inverse (aevalAeval M.coord z (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem integral_iff_local_conditions (c : σ.Γ) (P : PadicComplexValuation k K) : (h.exists_chart_for_parameter_fiber c).Num_100 P ↔
    σ.valuation_class_condition M.exists_valuation_adapted_coordinates (M.red z) (exists_local_hypersurface_presentation (witt_to_projective_point x)) (section_polynomial (witt_to_projective_point x)) c P := by
  rw [BivariatePolynomialData.Num_100, h.reduction_chart_x, h.reduction_chart_y, h.chart_polynomial_eq_local_equation, reduce_hypersurface_presentation]

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem exists_upper_triangular_factor (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (section_polynomial x s) =
    aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, wed_100⟩ := h.core.section_coordinate_relation h.aeval_eq_zero (h.section_polynomial_evaluation_relation c 1)
    (h.section_polynomial_evaluation_relation c 2) (h.is_unit_section_denominator c) (h.reduce_bivariate_eval c)
  exact ⟨κ, hκ, wed_100⟩

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem chart_coordinate_cross_identity (c c' : σ.Γ) :
    (h.exists_chart_for_parameter_fiber c').x * aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s c' 0)) =
      aevalAeval (h.exists_chart_for_parameter_fiber c).x (h.exists_chart_for_parameter_fiber c).y (auxiliary_variable_polynomial_transform x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, wed_100⟩ := h.exists_upper_triangular_factor c
  have h0 := wed_100 (σ.s c' 0)
  have h1 := wed_100 (σ.s c' 1)
  rw [σ.weight_eq_four] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.section_polynomial_evaluation_relation c' 1

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem weighted_finset_estimate (P : PadicComplexValuation k K) : ∃ c, (h.exists_chart_for_parameter_fiber c).Num_100 P := by
  rcases h.finite_condition_of_core.toPolynomialReconstructionConditions.cover P with hP | hP
  · exact ⟨_, (h.integral_iff_local_conditions _ P).2 hP⟩
  · exact ⟨_, (h.integral_iff_local_conditions _ P).2 hP⟩

theorem valuation_condition_of_prime_window (P : PadicComplexValuation k K) : M.relative_derivation_value_attainment (chart_coordinate_value x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.weighted_finset_estimate P
  exact hc.valuation_condition_of_prime_window h.valuation_growth_of_transcendental

theorem nonempty_regular_valuation_lift : Nonempty (RegularValuationLift M (chart_coordinate_value x M.coord z)) :=
  w_arith.scalar_extension_condition_1.nonempty_regular_valuation_lift fun P => by
    obtain ⟨c, hc⟩ := h.weighted_finset_estimate P
    exact hc.exists_plane_parametrization_lift

end AdaptedPolynomialRoot

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1

module
public import P.ExistsEtaleFactorization_M42218
public import P.ValuationPrimePowLe_M92352
public import P.MonicRelationFromPointwiseBounds_M06574
public import P.MonicRelationCertificate_M75205

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def PrimitiveElementDerivationData.map_bivariate_fraction (P : PrimitiveElementDerivationData A) (b : BranchCoordinateData s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* prime_poly_ring p T) : BivariateFractionData p T where
  G := (b.exists_local_hypersurface_presentation c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (prime_polynomial_eval.comp g)
  m := (P.auxiliary_poly ^ e).map (prime_polynomial_eval.comp g)
  a := P.a.map (prime_polynomial_eval.comp g)
  U := P.size_le_1.map (mapRingHom (prime_polynomial_eval.comp g))

def PrimitiveElementDerivationData.branch_coordinate_polynomial (P : PrimitiveElementDerivationData A) (b : BranchCoordinateData s A) (c : s.σ.Γ) (i j : chart_finite_index s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.auxiliary_variable_polynomial_transform c (s.basis i) %ₘ b.exists_local_hypersurface_presentation c) ^ m * (b.auxiliary_variable_polynomial_transform c (s.basis j) %ₘ b.exists_local_hypersurface_presentation c) * P.size_le_4 ^ r

variable {b : BranchCoordinateData s A} {P : PrimitiveElementDerivationData A} {c c' : s.σ.Γ} {e : ℕ} {x : WittCoordinatePoint p A}

private theorem lift_map_truncated_coeff (x : WittCoordinatePoint p A) (Q : A[X][Y]) :
    polynomial_condition_of_prime_lift (Q.map (mapRingHom x.truncated_coefficient_matrix)) = Q.map (mapRingHom x.exists_surjective_residue_map_1) := by
  rw [polynomial_condition_of_prime_lift, Polynomial.map_map, mapRingHom_comp, x.eval_comp_truncated_matrix]

namespace BranchCoordinateAlgebra

variable (C : BranchCoordinateAlgebra b x) (c : s.σ.Γ)

private theorem point_coordinate_specialization : C.M.red (C.point_core_condition.exists_chart_for_parameter_fiber c).x = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_x_coord C.has_100 c := by
  rw [C.point_core_condition.reduction_chart_x, BranchCoordinateAlgebra.core_base_change, C.fiber_of_bijective_sections, C.residue_map_eq_of_prime]

private theorem reduction_point_coordinate : C.M.red (C.point_core_condition.exists_chart_for_parameter_fiber c).y = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_y C.has_100 c := by
  rw [C.point_core_condition.reduction_chart_y, BranchCoordinateAlgebra.core_base_change, C.fiber_of_bijective_sections, C.residue_map_eq_of_prime]

private theorem map_local_presentation : polynomial_condition_of_prime_lift (C.point_core_condition.exists_chart_for_parameter_fiber c).G = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).exists_local_hypersurface_presentation c := by
  rw [C.point_core_condition.chart_polynomial_eq_local_equation, ValuativeRankOneBounds.reduce_hypersurface_presentation, BranchCoordinateAlgebra.core_base_change]

end BranchCoordinateAlgebra

private theorem BranchCoordinateAlgebra.branch_transition_value_is_unit (C : BranchCoordinateAlgebra b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.point_core_condition.exists_chart_for_parameter_fiber c).x (C.point_core_condition.exists_chart_for_parameter_fiber c).y ((b.map_abelian_variety_points x.truncated_coefficient_matrix).auxiliary_variable_polynomial_transform c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, wed_100⟩ := C.point_core_condition.exists_upper_triangular_factor c
  have hu := C.point_core_condition.is_unit_section_denominator c'
  rw [show ValuativeRankOneBounds.chart_coordinate_value (b.map_abelian_variety_points x.truncated_coefficient_matrix).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (ValuativeRankOneBounds.section_polynomial (b.map_abelian_variety_points x.truncated_coefficient_matrix).core (s.σ.s c' 0)) from rfl, wed_100] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.normalized_branch_scaling (h : P.IsNormalizedClassScaling b c c' e) (he : 0 < e) (C : BranchCoordinateAlgebra b x) :
    (P.map_bivariate_fraction b c e x.truncated_coefficient_matrix).MonicRelationCertificate (C.point_core_condition.exists_chart_for_parameter_fiber c) (C.point_core_condition.exists_chart_for_parameter_fiber c') := by
  have hn : (P.map_bivariate_fraction b c e x.truncated_coefficient_matrix).n = (P.map_abelian_variety_points x.exists_surjective_residue_map_1).n := by
    show P.n.map (prime_polynomial_eval.comp x.truncated_coefficient_matrix) = P.n.map x.exists_surjective_residue_map_1
    rw [x.eval_comp_truncated_matrix]
  have hr := h.map x.exists_surjective_residue_map_1
  refine ⟨(BranchCoordinateData.hypersurface_presentation_map b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.point_coordinate_specialization, C.reduction_point_coordinate, C.map_local_presentation]
    exact (b.map_abelian_variety_points x.exists_surjective_residue_map_1).function_field_presentation_of_point C.has_100 c
  · set u := (C.point_core_condition.exists_chart_for_parameter_fiber c).x
    set v := (C.point_core_condition.exists_chart_for_parameter_fiber c).y
    obtain ⟨q, hq⟩ := (h.map x.truncated_coefficient_matrix).fraction
    have hz : aevalAeval u v ((b.map_abelian_variety_points x.truncated_coefficient_matrix).exists_local_hypersurface_presentation c) = 0 := (C.point_core_condition.exists_chart_for_parameter_fiber c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.point_core_condition.chart_coordinate_cross_identity c c'
    refine (C.branch_transition_value_is_unit c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.map_abelian_variety_points x.truncated_coefficient_matrix).den) = _ * aevalAeval u v (P.map_abelian_variety_points x.truncated_coefficient_matrix).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.point_core_condition.exists_chart_for_parameter_fiber c').x]
    exact congrArg (· * _) hx
  · exact (h.weighted_coeff.monic_of_monic_specializations.pow e).map _
  · rw [hn]
    exact hr.nonzero.local_factor_congruence
  · simpa [PrimitiveElementDerivationData.map_bivariate_fraction] using Polynomial.map_dvd (prime_polynomial_eval.comp x.truncated_coefficient_matrix) h.exists_integer_of_power_basis_exists_root
  · intro Q hQx h_loc_10099
    rw [C.point_coordinate_specialization] at hQx h_loc_10099
    rw [hn] at h_loc_10099
    unfold BivariatePolynomialData.Num_100
    rw [C.point_coordinate_specialization, C.reduction_point_coordinate, C.map_local_presentation]
    exact hr.first_point_derivative_bound C.has_100 hQx h_loc_10099
  · intro Q hQ
    rw [C.point_coordinate_specialization, hn] at hQ
    unfold BivariatePolynomialData.Num_100
    rw [C.point_coordinate_specialization, C.reduction_point_coordinate, C.map_local_presentation]
    exact hr.second_point_derivative_bound C.has_100 he hQ
  · rw [C.point_coordinate_specialization, C.reduction_point_coordinate]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).function_field_presentation_of_point C.has_100 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_x_coord C.has_100 c)
      ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_y C.has_100 c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [PrimitiveElementDerivationData.map_bivariate_fraction]
    rw [lift_map_truncated_coeff, lift_map_truncated_coeff, lift_map_truncated_coeff, x.eval_comp_truncated_matrix,
      ← BranchCoordinateData.hypersurface_presentation_map]
    rw [PrimitiveElementDerivationData.auxiliary_poly_map] at e1
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem coordinate_power_relation {K : Type} [Field K] {is_term_sum sj integral_matrix_hypotheses_of_growth off_diagonal_entry_eq_zero d gy u mem_succ_of_bounded_iteration : K} {wi cone_coordinate_coefficient m r k : ℕ}
    (hd : d ≠ 0) (ha : integral_matrix_hypotheses_of_growth * d ^ wi = is_term_sum * gy ^ (wi * k)) (hb : off_diagonal_entry_eq_zero * d ^ cone_coordinate_coefficient = sj * gy ^ (cone_coordinate_coefficient * k))
    (mem_adjoint_orbit_approximation_1 : gy ^ k * u = mem_succ_of_bounded_iteration) (hm : wi * m + cone_coordinate_coefficient = r) :
    is_term_sum ^ m * sj / d ^ r * mem_succ_of_bounded_iteration ^ r = integral_matrix_hypotheses_of_growth ^ m * off_diagonal_entry_eq_zero * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← mem_adjoint_orbit_approximation_1]
  calc is_term_sum ^ m * sj * (gy ^ k * u) ^ r = (is_term_sum * gy ^ (wi * k)) ^ m * (sj * gy ^ (cone_coordinate_coefficient * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (integral_matrix_hypotheses_of_growth * d ^ wi) ^ m * (off_diagonal_entry_eq_zero * d ^ cone_coordinate_coefficient) * u ^ r := by rw [ha, hb]
    _ = integral_matrix_hypotheses_of_growth ^ m * off_diagonal_entry_eq_zero * u ^ r * d ^ r := by rw [← hm]; ring

theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.mapped_polynomial_value_bound (h : P.IsNormalizedClassScaling b c c' e) (he : 0 < e) (C : BranchCoordinateAlgebra b x)
    {i j : chart_finite_index s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.padic_matrix_coefficient i j m = (P.map_bivariate_fraction b c e x.truncated_coefficient_matrix).value_1
      ((P.branch_coordinate_polynomial b c i j m (p + 1)).map (mapRingHom x.exists_surjective_residue_map_1)) (p + 1) := by
  classical
  have hG : (b.exists_local_hypersurface_presentation c).Monic := ValuativeRankOneBounds.local_presentation_monic b.core c
  have hB : (P.branch_coordinate_polynomial b c i j m (p + 1)).map (mapRingHom x.exists_surjective_residue_map_1) =
      ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).auxiliary_variable_polynomial_transform c (s.basis i) %ₘ (b.map_abelian_variety_points x.exists_surjective_residue_map_1).exists_local_hypersurface_presentation c) ^ m *
        ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).auxiliary_variable_polynomial_transform c (s.basis j) %ₘ (b.map_abelian_variety_points x.exists_surjective_residue_map_1).exists_local_hypersurface_presentation c) *
          (P.map_abelian_variety_points x.exists_surjective_residue_map_1).size_le_4 ^ (p + 1) := by
    simp only [PrimitiveElementDerivationData.branch_coordinate_polynomial, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      BranchCoordinateData.auxiliary_transform_map, BranchCoordinateData.hypersurface_presentation_map]
    rfl
  have hn : ∀ t : C.has_100.K, aeval t (P.map_bivariate_fraction b c e x.truncated_coefficient_matrix).n = aeval t (P.map_abelian_variety_points x.exists_surjective_residue_map_1).n := by
    intro t
    show aeval t (P.n.map (prime_polynomial_eval.comp x.truncated_coefficient_matrix)) = aeval t (P.n.map x.exists_surjective_residue_map_1)
    rw [x.eval_comp_truncated_matrix]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold BranchCoordinateAlgebra.padic_matrix_coefficient
  refine C.family.bounded_degree_rational_derivative_relation C.point_core_condition.valuation_growth_of_transcendental (h.normalized_branch_scaling he C) ?_ (by omega) ?_
  · rw [C.fiber_of_bijective_sections]
    exact C.branch_coordinate_weight_bound hm
  rw [C.point_coordinate_specialization, C.reduction_point_coordinate, C.fiber_of_bijective_sections, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.exists_surjective_residue_map_1).polar
  have hsep := (b.map_abelian_variety_points x.exists_surjective_residue_map_1).valuation_condition_of_reconstruction C.has_100
  have hd := (parameter_iff_derivation_ne_zero hsep).1 (C.has_100.finite_condition_of_core.exists_chart_for_parameter_fiber c).valuation_growth_of_transcendental
  have ha := (b.map_abelian_variety_points x.exists_surjective_residue_map_1).coordinate_pow_eq_mul_derivative C.has_100 c i
  have hb := (b.map_abelian_variety_points x.exists_surjective_residue_map_1).coordinate_pow_eq_mul_derivative C.has_100 c j
  have hz := ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).function_field_presentation_of_point C.has_100 c).aeval_eq_zero
  have orbit_height : ∀ N : (PrimeLocalAnalysis.padic_matrix_set_transform p)[X][Y],
      aevalAeval ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_x_coord C.has_100 c) ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_y C.has_100 c)
        (N %ₘ (b.map_abelian_variety_points x.exists_surjective_residue_map_1).exists_local_hypersurface_presentation c) =
      aevalAeval ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_x_coord C.has_100 c) ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_y C.has_100 c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).exists_local_hypersurface_presentation c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have mem_adjoint_orbit_approximation_1 := congrArg
    (aevalAeval ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_x_coord C.has_100 c) ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).point_y C.has_100 c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at mem_adjoint_orbit_approximation_1
  simp only [map_mul, map_pow, orbit_height]
  exact coordinate_power_relation hd ha hb mem_adjoint_orbit_approximation_1 hm

end w_arith.scalar_extension_condition_1

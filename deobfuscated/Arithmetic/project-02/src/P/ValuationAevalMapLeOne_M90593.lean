module
public import P.PlaneInterpolationBound_M27813
public import P.UnitIffIteratedDerivativeBound_M35832
public import P.ScalarExtensionTernaryMap_M53012
public import P.ValuationExponentPow_M53075
public import P.PolynomialMapOfCoefficients_M83552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.BoundedBivariateRepresentative A num (C.local_pair_coordinate A B 1 * C.regular_away_from_pole_criterion A))
  (hden : C.BoundedBivariateRepresentative A den (C.local_pair_coordinate A B 0 * C.regular_away_from_pole_criterion A))
include hnum hden

omit hnum hden in
private theorem coordinate_derivation_ne_zero : rat_func_derivation X.F (C.x_coord A) (C.x_coord B) ≠ 0 := by
  have hA' := ((C.smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition).transcendental
  have hA := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L hA'
  have hB := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L ((C.smooth_coordinates_of_affine_open B).coordinate_data_of_field_condition).transcendental
  intro h0
  have h1 := rat_func_derivation_chain_rule hA hB (algebraMap X.K X.L (C.x_coord A))
  rw [rat_func_derivation_self_1 hA, ← map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem coordinate_pair_derivation_identity :
    aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) den num) =
      C.regular_away_from_pole_criterion A * (C.local_pair_coordinate A B 0 * C.regular_away_from_pole_criterion A) ^ 2 * rat_func_derivation X.F (C.x_coord A) (C.x_coord B) := by
  have hp := (C.smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition
  have hd : rat_func_derivation X.F (C.x_coord A) (C.x_coord A) = 1 :=
    ResidueFieldSpecialization.rat_func_derivation_self X.exists_seq_lift_with_algebraic_extension X.L hp.transcendental
  have has_deriv_at_radial_eval (u : X.F[X][Y]) : aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_combine (C.G A) u) =
      C.regular_away_from_pole_criterion A * rat_func_derivation X.F (C.x_coord A) (aevalAeval (C.x_coord A) (C.affine_y A) u) := by
    simpa [hd] using implicit_polynomial_derivative_identity (rat_func_derivation X.F (C.x_coord A)) hp.aeval_eq_zero u
  obtain ⟨h_ne_zero_861, hP, -⟩ := (C.smooth_coordinates_of_affine_open A).local_factor_congruence
  obtain ⟨hB0, -, -⟩ := (C.smooth_coordinates_of_affine_open B).local_factor_congruence
  have hq : aevalAeval (C.x_coord A) (C.affine_y A) num =
      C.x_coord B * aevalAeval (C.x_coord A) (C.affine_y A) den := by
    rw [hnum.eq, hden.eq]
    simp only [local_pair_coordinate, x_coord, triple_invariant]
    field_simp
  simp only [scalar_extension_ternary, map_sub, map_mul, has_deriv_at_radial_eval]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem aeval_ternary_extension_ne_zero : aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) den num) ≠ 0 := by
  obtain ⟨h_ne_zero_861, hP, -⟩ := (C.smooth_coordinates_of_affine_open A).local_factor_congruence
  obtain ⟨hB0, -, -⟩ := (C.smooth_coordinates_of_affine_open B).local_factor_congruence
  rw [C.coordinate_pair_derivation_identity A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.coordinate_derivation_ne_zero A B)
  simp only [local_pair_coordinate]
  exact div_ne_zero hB0 h_ne_zero_861

omit hnum hden in
private theorem valuation_aeval_map_le_one {P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.exists_seq_lift_with_algebraic_extension]
  exact valuation_aeval_le_one_of_le_one_1 P ht _

omit hnum hden in
private theorem valuation_map_eq_one_of_eq_one (P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.valuation_eq_exp_neg_valuation_exponent h0, IsScalarTower.algebraMap_apply X.F X.exists_seq_lift_with_algebraic_extension X.L, P.order_constant_eq_zero, neg_zero, WithZero.exp_zero]

private theorem affine_coordinate_quotient_formula (hlc : C.distinguished_function A B ≠ 0) :
    (C.valuation_comparison_of_linear_forms (.inl A)).plane_parametrization_condition (aeval (C.x_coord A) ((C.scaled_ball_mean_le_integral A * C.frame_polynomial A B) ^ (s.weighted_basis_size - 1)) /
      aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) den num)) := by
  have hA : SmoothPlanePresentation _ _ _ := C.smooth_coordinates_of_affine_open A
  have hB : SmoothPlanePresentation _ _ _ := C.smooth_coordinates_of_affine_open B
  have h_mem_2162 := (C.smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))).natDegree = s.σ.eight_times_genus_sub_one := by
    rw [natDegree_map_eq_of_injective hinj, (C.smooth_coordinates_of_affine_open A).nat_degree_eq hg]
    rfl
  have hn1 : 1 ≤ s.σ.eight_times_genus_sub_one := by simp only [ValuativeRankOneBounds.eight_times_genus_sub_one]; omega
  have h_loc_16021 := C.aeval_ternary_extension_ne_zero A B hnum hden
  set J := aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) den num) with blo_104
  have hxA : algebraMap X.K X.L (C.x_coord A) = triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.affine_y A) = ternary_expression fun i => algebraMap X.K X.L (monomial_triple e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.x_coord B) = triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la B) i) :=
    map_div₀ _ _ _
  have com_102 (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.x_coord A) (C.affine_y A) q) =
      aevalAeval (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
        (ternary_expression fun i => algebraMap X.K X.L (monomial_triple e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) := by
    rw [ResidueFieldSpecialization.algebra_map_aeval_aeval, hxA, hyA, ResidueFieldSpecialization.aeval_aeval_map_algebra_map]
  have mem_adjoint_orbit_approximation_1 (q : X.F[X]) : algebraMap X.K X.L (aeval (C.x_coord A) q) =
      aeval (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine integral_over_adjoin_of_nonnegative_orders X.exists_seq_lift_with_algebraic_extension X.L h_mem_2162.transcendental fun P hP => ?_
  have hx : P.1 (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i)) ≤ 1 := by
    rw [← hxA, ← PadicComplexValuation.valuation_exponent_nonneg]
    exact hP
  have he : s.weighted_basis_size - 1 ≠ 0 := by
    simp only [WeightedBasisData.weighted_basis_size]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A * C.frame_polynomial A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  have h_lt_781 : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 h_loc_16021
  have h_loc_23187 : algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A * C.frame_polynomial A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, PadicComplexValuation.ord_div P (pow_ne_zero _ h_loc_23187) h_lt_781, PadicComplexValuation.valuation_exponent_pow]
  have ha : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A * C.frame_polynomial A B))) := by
    rw [PadicComplexValuation.valuation_exponent_nonneg, mem_adjoint_orbit_approximation_1]
    exact valuation_aeval_map_le_one hx _
  have h_le_7274 : P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L J) ≤
      (s.weighted_basis_size - 1 : ℕ) * P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A * C.frame_polynomial A B))) := by
    rcases ha.eq_or_lt with ha0 | harnack_imaginary_part
    · have hsplit : algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A * C.frame_polynomial A B)) =
          algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A)) *
            algebraMap X.K X.L (aeval (C.x_coord A) (C.frame_polynomial A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at h_loc_23187
      have hr0 := left_ne_zero_of_mul h_loc_23187
      have hm0 := right_ne_zero_of_mul h_loc_23187
      have h_le_7653 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A))) := by
        rw [PadicComplexValuation.valuation_exponent_nonneg, mem_adjoint_orbit_approximation_1]
        exact valuation_aeval_map_le_one hx _
      have h_le_4818 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.frame_polynomial A B))) := by
        rw [PadicComplexValuation.valuation_exponent_nonneg, mem_adjoint_orbit_approximation_1]
        exact valuation_aeval_map_le_one hx _
      have hsum := ha0
      rw [hsplit, P.valuation_exponent_mul hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A))) = 1 := by
        rw [P.valuation_eq_exp_neg_valuation_exponent hr0, show P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.x_coord A) (C.frame_polynomial A B))) = 1 := by
        rw [P.valuation_eq_exp_neg_valuation_exponent hm0, show P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.frame_polynomial A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : iterated_derivative_bound (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
          (ternary_expression fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) P := by
        refine hA.energy_gap_le_perturbed_norm_sq.iterated_derivative_bound_of_unit_leading hx ?_
        rw [hnA, outer_coeff_map, aeval_map_algebraMap, ← mem_adjoint_orbit_approximation_1]
        exact hr1
      have hχ : aevalAeval (C.x_coord A) (C.dedekind_field_element A B) (C.base_binary_polynomial A B) = 0 :=
        (C.local_value_transformed_coordinate A B).1.aeval_adjoin_relation_eq_zero
      have hχ' : aevalAeval (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
          (algebraMap X.K X.L (C.dedekind_field_element A B))
          ((C.base_binary_polynomial A B).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) = 0 := by
        rw [ResidueFieldSpecialization.aeval_aeval_map_algebra_map, ← hxA, ← ResidueFieldSpecialization.algebra_map_aeval_aeval, hχ, map_zero]
      have h_monic_17 := ((C.valuation_comparison_of_linear_forms (.inl A)).adjoin_relation_monic (C.dedekind_field_element A B)).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))
      have hlm : algebraMap X.K X.L (aeval (C.x_coord A) (C.frame_polynomial A B)) =
          algebraMap X.F X.L (C.distinguished_function A B) * algebraMap X.K X.L (aeval (C.x_coord A) ((C.base_binary_polynomial A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.x_coord A) (Polynomial.C (C.distinguished_function A B) * (C.base_binary_polynomial A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, valuation_map_eq_one_of_eq_one P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
          (((C.base_binary_polynomial A B).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← mem_adjoint_orbit_approximation_1]
        exact hm1
      have hunit := valuation_root_eq_one_of_unit_constant h_monic_17 hχ' hx hconst
      rw [C.monomial_quotient_formula A B] at hunit
      have hgB := (hA.unit_iff_iterated_derivative_bound hB hnA hx).1 hunit
      have hW := valuation_bound_of_iterated_derivative hA hB hgA hgB
      have h_lt_451 : algebraMap X.K X.L J = aevalAeval (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
          (ternary_expression fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))) *
          ((algebraMap X.K X.L (monomial_triple e (la B) 0) / algebraMap X.K X.L (monomial_triple e (la A) 0)) *
            aevalAeval (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
              (ternary_expression fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))))) ^ 2 *
          rat_func_derivation X.exists_seq_lift_with_algebraic_extension (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la A) i))
            (triple_invariant fun i => algebraMap X.K X.L (monomial_triple e (la B) i)) := by
        rw [blo_104, C.coordinate_pair_derivation_identity A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L h_mem_2162.transcendental, hxA, hxB, derivative_map, ← com_102, local_pair_coordinate, map_div₀]
      have h_loc_36 : P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L J) = 0 := by
        rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, h_lt_451, hW, WithZero.log_one, neg_zero]
      rw [h_loc_36, ← ha0, mul_zero]
    · have h_loc_1758 : bivariate_total_degree_le_1 s.σ.eight_times_genus_sub_one den := by
        obtain ⟨N, hN, hT⟩ := C.exists_bounded_bivariate_polynomial A B 0
        rwa [BoundedBivariateRepresentative.plane_interpolation_bound C A hden hN]
      have h_le_7275 : bivariate_total_degree_le_1 s.σ.eight_times_genus_sub_one num := by
        obtain ⟨N, hN, hT⟩ := C.exists_bounded_bivariate_polynomial A B 1
        rwa [BoundedBivariateRepresentative.plane_interpolation_bound C A hnum hN]
      have hW := bivariate_total_degree_le_1.scalar_extension_ternary ((C.smooth_coordinates_of_affine_open A).of_forall_coeff_eval hg) h_loc_1758 h_le_7275
      have h_lt_451 := com_102 (scalar_extension_ternary (C.G A) den num)
      rw [← blo_104] at h_lt_451
      have hle := order_aeval_aeval_le_mul_finrank hA.transcendental hA.triple_invariant_theta_translate
        (hW.map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) (h_lt_451 ▸ h_lt_781) P
      rw [← h_lt_451, ← hA.energy_gap_le_perturbed_norm_sq.natDegree_eq, hnA] at hle
      have hpp : ((s.weighted_basis_size - 1 : ℕ) : ℤ) = 4 * (s.σ.eight_times_genus_sub_one : ℤ) ^ 2 - 1 := by
        simp only [WeightedBasisData.weighted_basis_size]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.eight_times_genus_sub_one ^ 2)]
        ring
      rw [hpp]
      have h_loc_6540 : (1 : ℤ) ≤ s.σ.eight_times_genus_sub_one := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.eight_times_genus_sub_one from rfl] at hle
      push_cast at hle
      have h_le_3927 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A * C.frame_polynomial A B))) := harnack_imaginary_part
      have hm := mul_le_mul_of_nonneg_left h_le_3927 (show (0 : ℤ) ≤ 4 * (s.σ.eight_times_genus_sub_one : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem ternary_evaluation_quotient (hlc : C.distinguished_function A B ≠ 0) :
    ∃ U, C.BoundedBivariateRepresentative A U (aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A ^ s.weighted_basis_size * C.frame_polynomial A B ^ s.weighted_basis_size) /
      aevalAeval (C.x_coord A) (C.affine_y A) (scalar_extension_ternary (C.G A) den num)) := by
  have h_mem_2162 := (C.smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition
  have hn := (C.smooth_coordinates_of_affine_open A).nat_degree_eq s.σ.two_le
  have hn1 : 1 ≤ s.σ.eight_times_genus_sub_one := by have := s.σ.two_le; simp only [ValuativeRankOneBounds.eight_times_genus_sub_one]; omega
  obtain ⟨N, -, hN⟩ := Frame.plane_parametrization_condition.exists_bivariate_remainder_of_degree_lt (η := C.valuation_comparison_of_linear_forms (.inl A)) (y := C.affine_y A)
    (G := C.G A) h_mem_2162 (C.affine_coordinate_quotient_formula A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := exists_bezout_outer_coeff (G := C.G A) (n := s.σ.eight_times_genus_sub_one) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.frame_polynomial A B)) %ₘ C.G A, ?_⟩
  convert C.bounded_representative_mod_monic A (N * V * Polynomial.C (C.frame_polynomial A B)) using 1
  have hUV' := congrArg (aevalAeval (C.x_coord A) (C.affine_y A)) hUV
  rw [map_add, map_mul, map_mul, h_mem_2162.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.x_coord A) (C.affine_y A) N = _ * C.regular_away_from_pole_criterion A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.weighted_basis_size = q + 1 := ⟨s.weighted_basis_size - 1, by
    simp only [WeightedBasisData.weighted_basis_size]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.x_coord A) (C.scaled_ball_mean_le_integral A) = C.regular_away_from_pole_criterion A * aevalAeval (C.x_coord A) (C.affine_y A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end LocalPolynomialData

end w_arith.scalar_extension_condition_1

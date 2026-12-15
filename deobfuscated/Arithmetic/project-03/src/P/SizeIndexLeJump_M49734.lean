module
public import P.RegularAwayFromPoleCriterion_M80922
public import P.ComparisonGeneratorsEq_M90485
public import P.FiltrationSizeLeIterate_M37270
public import P.ApproximationBoundAevalAeval_M00066
public import P.ExistsCommonNumberField_M37099

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem filtration_size_bound {H : ℕ → ℕ} (hH : Num_100 H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G A) ≤ H^[i] b) (hN : C.BoundedBivariateRepresentative A N u)
    (hu : C.valuation_level J A (H^[i] b) u) : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size N ≤ H^[i + 60] b := by
  have exists_weighted_homogeneous_monic_relation : N.degree < (C.G A).natDegree := by
    rw [(C.smooth_coordinates_of_affine_open A).nat_degree_eq s.σ.two_le]
    exact hN.degree_lt
  have hu' : algebraic_approximation_bound X.F J (C.x_coord A) (C.affine_y A) (H^[i] b)
      (aevalAeval (C.x_coord A) (C.affine_y A) N) := by
    rw [hN.eq]
    exact hu
  exact PlaneFunctionFieldPresentation.filtration_size_le_iterate hH (C.smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition hE exists_weighted_homogeneous_monic_relation hu'

variable (hG : Num_100 G) (hs : s.UniformBasisBound b) (h : C.ArithmeticChartSizeBound J b)
  {A B : s.σ.Γ} {P : PrimitiveElementDerivationData X.F} (hP : C.PrimitiveFractionBounds A B P)
include hG hs h

omit hs in
theorem ArithmeticChartSizeBound.filtration_size_le_jump {N : X.F[X][Y]} {u : X.K} (hN : C.BoundedBivariateRepresentative A N u) (hu : C.valuation_level J A b u) :
    (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size N ≤ jump_1 G b :=
  hG.le_jump_of_le_iterate (n := 0 + 60) (by norm_num) (filtration_size_bound hG (i := 0) (h.exists_local_hypersurface_presentation A) hN hu)

include hP

omit hs in
theorem ArithmeticChartSizeBound.numerator_size_le : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.num ≤ jump_1^[2] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 1
  have h1 : C.valuation_level J A ((jump_1^[1] G)^[1] b) (C.regular_away_from_pole_criterion A) := h.regular_away_from_pole_criterion hG A A
  have h0 : C.valuation_level J A ((jump_1^[1] G)^[1] b) (C.local_pair_coordinate A B 1) := (h.ratio A B 1).mono (hH.hei_100 1 le_rfl)
  have hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G A) ≤ (jump_1^[1] G)^[2] b := hH.hei_100 2 (h.exists_local_hypersurface_presentation A)
  exact hG.le_jump_succ_of_le_iterate (k := 1) (n := 2 + 60) (by norm_num)
    (filtration_size_bound hH hE hP.num (algebraic_approximation_bound.mul hH h0 h1))

omit hs in
theorem ArithmeticChartSizeBound.denominator_size_le : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.den ≤ jump_1^[2] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 1
  have h1 : C.valuation_level J A ((jump_1^[1] G)^[1] b) (C.regular_away_from_pole_criterion A) := h.regular_away_from_pole_criterion hG A A
  have h0 : C.valuation_level J A ((jump_1^[1] G)^[1] b) (C.local_pair_coordinate A B 0) := (h.ratio A B 0).mono (hH.hei_100 1 le_rfl)
  have hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G A) ≤ (jump_1^[1] G)^[2] b := hH.hei_100 2 (h.exists_local_hypersurface_presentation A)
  exact hG.le_jump_succ_of_le_iterate (k := 1) (n := 2 + 60) (by norm_num)
    (filtration_size_bound hH hE hP.den (algebraic_approximation_bound.mul hH h0 h1))

theorem ArithmeticChartSizeBound.size_index_le_jump : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size P.n ≤ jump_1 G b := by
  rw [hP.n_eq]
  have hpd : s.σ.eight_times_genus_sub_one ≤ G^[0 + 3] b := hs.model.genus_expression_le_iterate_add_three (i := 0) hG
  have hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G A) ≤ G^[3] b := hG.hei_100 3 (h.exists_local_hypersurface_presentation A)
  have hd : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size (C.scaled_ball_mean_le_integral A) ≤ G^[3 + 9] b := (field_weight_filtration X.F J).outer_coeff_size_le hG hpd hE
  have hk : s.weighted_basis_size ≤ G^[3 + 9] b := hG.up (hs.weighted_basis_size_le_iterate (i := 0) hG) (by norm_num)
  exact hG.le_jump_of_le_iterate (n := 3 + 9 + 1) (by norm_num) ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG hd hk)

theorem ArithmeticChartSizeBound.size_bound_le_double_jump : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.size_le_4 ≤ jump_1^[2] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 1
  have hn : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size P.n ≤ (jump_1^[1] G)^[1] b := h.size_index_le_jump hG hs hP
  have hx : C.valuation_level J A ((jump_1^[1] G)^[0 + 1] b) (C.x_coord A) := algebraic_approximation_bound.left hH
  have ha := algebraic_approximation_bound.aeval hH hx hn
  have hpd : s.σ.eight_times_genus_sub_one ≤ (jump_1^[1] G)^[1] b :=
    hG.le_jump_of_le_iterate (n := 0 + 3) (by norm_num) (hs.model.genus_expression_le_iterate_add_three (i := 0) hG)
  have h1 : C.valuation_level J A ((jump_1^[1] G)^[1] b) (C.regular_away_from_pole_criterion A) := h.regular_away_from_pole_criterion hG A A
  have hp := algebraic_approximation_bound.pow hH h1 hpd
  have hq := algebraic_approximation_bound.hol_100 hH ha (hp.up hH (by norm_num))
  have hE : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size (C.G A) ≤ (jump_1^[1] G)^[1 + 5 + 1] b := hH.hei_100 _ (h.exists_local_hypersurface_presentation A)
  exact hG.le_jump_succ_of_le_iterate (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (filtration_size_bound hH hE hP.polar hq)

theorem ArithmeticChartSizeBound.character_size_le_triple_jump : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.χ ≤ jump_1^[3] G b := by
  rw [hP.eqn]
  have hH := hG.prime_power_window_iterate_jump_1 2
  have h_loc_6251 : jump_1 G b ≤ (jump_1^[2] G)^[1] b := hG.le_jump_iterate_of_le (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.eight_times_genus_sub_one ≤ (jump_1^[2] G)^[1] b :=
    (hG.le_jump_of_le_iterate (n := 0 + 3) (by norm_num) (hs.model.genus_expression_le_iterate_add_three (i := 0) hG)).trans h_loc_6251
  have h0 : C.valuation_level J A ((jump_1^[2] G)^[1] b) (C.local_pair_coordinate A B 0) := (h.ratio A B 0).mono (hH.hei_100 1 le_rfl)
  have h1 : C.valuation_level J A ((jump_1^[2] G)^[1 + 1] b) (C.regular_away_from_pole_criterion B) := (h.regular_away_from_pole_criterion hG A B).mono (h_loc_6251.trans (hH.up le_rfl (by norm_num)))
  have hu : C.valuation_level J A ((jump_1^[2] G)^[1 + 1 + 1] b) (C.dedekind_field_element A B) :=
    algebraic_approximation_bound.mul hH (algebraic_approximation_bound.pow hH h0 hpd) h1
  have hb : b ≤ (jump_1^[2] G)^[3] b := hH.hei_100 3 le_rfl
  have hc := ArithmeticChartSizeBound.size_adjoin_relation_le hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.local_value_transformed_coordinate A B).1
  exact hG.le_jump_succ_of_le_iterate (k := 2) (n := 3 + 1) (by norm_num) (hG.le_iterate_jump_succ (k := 2) le_rfl hc)

theorem ArithmeticChartSizeBound.auxiliary_pow_size_le : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size (P.auxiliary_poly ^ s.weighted_basis_size) ≤ jump_1^[4] G b := by
  have hH := hG.prime_power_window_iterate_jump_1 3
  have hχ : (field_weight_filtration X.F J).energy_gap_le_perturbed_norm_sq.size P.χ ≤ (jump_1^[3] G)^[1] b := h.character_size_le_triple_jump hG hs hP
  have hc0 : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size (P.χ.coeff 0) ≤ (jump_1^[3] G)^[1 + 1] b :=
    (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hH hχ 0
  have hc : (field_weight_filtration X.F J).size P.lcInv ≤ (jump_1^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, LocalPolynomialData.distinguished_function, filtration_size_inv, ← hP.eqn]
    exact (field_weight_filtration X.F J).exp_bound_of_scale_separation hH hc0 _
  have hm : (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.size P.auxiliary_poly ≤ (jump_1^[3] G)^[3 + 1] b :=
    (field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.mat_101 hH ((field_weight_filtration X.F J).size_const_le_iterate hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.weighted_basis_size ≤ (jump_1^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.le_jump_iterate_of_le (k := 1)
      (hG.le_jump_of_le_iterate (n := 0 + 5) (by norm_num) (hs.weighted_basis_size_le_iterate (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.le_jump_succ_of_le_iterate (k := 3) (n := 3 + 1 + 1) (by norm_num) ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hH hm hk)

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

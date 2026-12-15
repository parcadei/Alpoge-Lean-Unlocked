module
public import P.ValuationAevalMapLeOne_M90593
public import P.MonicRelationFromPointwiseBounds_M28838
public import P.CoordinateDataOfFieldCondition_M12445
public import P.AevalBivariateReduction_M53450

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {A B : s.σ.Γ}
  {f : chart_finite_index s.σ.g → X.K} {b : BranchCoordinateData s X.F} {P : PrimitiveElementDerivationData X.F}

theorem PrimitiveFractionBounds.auxiliary_poly_eq_frame (h : C.PrimitiveFractionBounds A B P) : P.auxiliary_poly = C.frame_polynomial A B := by
  rw [PrimitiveElementDerivationData.auxiliary_poly, h.eqn, h.lcInv]

theorem PrimitiveFractionBounds.polynomial_condition_of_genus_bound (h : C.PrimitiveFractionBounds A B P) (hb : C.GaloisRestrictionWitness f b)
    (hm : coeff_eq_one_and_nat_degree_le (s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one) (C.frame_polynomial A B)) : P.IsNormalizedClassScaling b A B s.weighted_basis_size := by
  obtain ⟨hgA, h_loc_6093, hδ⟩ := (C.smooth_coordinates_of_affine_open A).local_factor_congruence
  obtain ⟨hgB, -, -⟩ := (C.smooth_coordinates_of_affine_open B).local_factor_congruence
  have prime_measure_eq_3 : rat_func_derivation X.F X.x (C.x_coord A) ≠ 0 := hδ
  have h_loc_14038 : PlaneFunctionFieldPresentation (C.x_coord A) (C.affine_y A) (C.G A) := (C.smooth_coordinates_of_affine_open A).coordinate_data_of_field_condition
  obtain ⟨t, -, ht⟩ := hb.exists_chart_for_parameter_fiber
  have key : ∀ c' j, aevalAeval (C.x_coord A) (C.affine_y A) (b.auxiliary_variable_polynomial_transform A (s.σ.s c' j)) =
      t • monomial_triple e (la c') j * C.regular_away_from_pole_criterion A ^ (4 * s.σ.eight_times_genus_sub_one) / rat_func_derivation X.F X.x (C.x_coord A) ^ 4 :=
    fun c' j => by rw [eq_div_iff (pow_ne_zero _ hδ)]; exact ht A c' j
  have exists_weighted_homogeneous_monic_relation : (C.valuation_comparison_of_linear_forms (.inl A)).residue_degree_eq_finrank_of_surjective = s.σ.eight_times_genus_sub_one := by
    rw [C.comparison_degree_eq_mul]; simp [WeightedBasisData.polynomial_index_degree]
  have hn : 1 ≤ s.σ.eight_times_genus_sub_one := by have := s.σ.two_le; simp only [ValuativeRankOneBounds.eight_times_genus_sub_one]; omega
  refine ⟨?fraction, h.nonzero, ?polar, ?wronskian, ?genus_polynomial_condition_2, ?coeff_nat_degree_le, ?eqn, ?weighted_coeff, h.exists_integer_of_power_basis_exists_root⟩
  case fraction =>
    rw [hb.exists_local_hypersurface_presentation A, ← h_loc_14038.laurent_aeval_eq_zero_iff]
    simp only [map_sub, map_mul, h.den.eq, h.num.eq, key, local_pair_coordinate, Algebra.smul_def]
    field_simp
    ring
  case polar =>
    rw [hb.exists_local_hypersurface_presentation A, ← h_loc_14038.laurent_aeval_eq_zero_iff]
    simp only [map_sub, map_mul, map_pow, h.polar.eq, aevalAeval_C]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ h_loc_6093), sub_self]
  case wronskian =>
    rw [hb.exists_local_hypersurface_presentation A, ← h_loc_14038.laurent_aeval_eq_zero_iff]
    simp only [map_sub, map_mul, aevalAeval_C]
    rw [h.wronskian.eq, mul_div_cancel₀ _ (C.aeval_ternary_extension_ne_zero A B h.num h.den), map_mul, sub_self]
  case genus_polynomial_condition_2 =>
    rw [h.eqn]
    refine ⟨?_, (Frame.adjoin_relation_nat_degree _).trans_le exists_weighted_homogeneous_monic_relation.le⟩
    have := (Frame.adjoin_relation_monic (η := C.valuation_comparison_of_linear_forms (.inl A)) (C.dedekind_field_element A B)).coeff_natDegree
    rwa [Frame.adjoin_relation_nat_degree, exists_weighted_homogeneous_monic_relation] at this
  case coeff_nat_degree_le =>
    intro j
    have := (C.local_value_transformed_coordinate A B).nat_degree_relation_coeff_le j
    rw [exists_weighted_homogeneous_monic_relation] at this
    rw [h.eqn]
    exact this
  case weighted_coeff =>
    rw [h.auxiliary_poly_eq_frame]; exact hm
  case eqn =>
    set n := s.σ.eight_times_genus_sub_one with h_arg_13580
    set r := C.dedekind_field_element A B with h_arg_1849
    set z := aevalAeval (C.x_coord A) (C.affine_y A) (b.auxiliary_variable_polynomial_transform A (s.σ.s A 0)) with h_arg_4264
    have hsum : ∑ j ∈ Finset.range (n + 1), aeval (C.x_coord A) ((C.base_binary_polynomial A B).coeff j) * r ^ j = 0 := by
      have h0 := (C.local_value_transformed_coordinate A B).1.aeval_adjoin_relation_eq_zero
      rw [as_sum_range_C_mul_X_pow ((C.valuation_comparison_of_linear_forms (.inl A)).adjoin_relation_polynomial (C.dedekind_field_element A B)), Frame.adjoin_relation_nat_degree,
        exists_weighted_homogeneous_monic_relation] at h0
      simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y] at h0
      exact h0
    have mem_adjoint_orbit_approximation_1 : aevalAeval (C.x_coord A) (C.affine_y A) (s.σ.bivariate_polynomial_1 b.exists_local_hypersurface_presentation (b.auxiliary_variable_polynomial_transform A) B) =
        aevalAeval (C.x_coord A) (C.affine_y A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 0)) ^ (n - 1) * C.regular_away_from_pole_criterion B := by
      rw [ValuativeRankOneBounds.bivariate_polynomial_1, ValuativeRankOneBounds.aeval_bivariate_reduction (u := C.x_coord B) (v := C.affine_y B) ?_ ?_
        (ValuativeRankOneBounds.local_presentation_degree_condition b.core B).derivative_coeff_bound]
      · have hBe := hb.exists_local_hypersurface_presentation B
        simp only [BranchCoordinateData.exists_local_hypersurface_presentation] at hBe
        rw [hBe, ← h_arg_13580]
      · rw [key, key]; simp only [x_coord, triple_invariant, Algebra.smul_def]; field_simp
      · rw [key, key]; simp only [affine_y, ternary_expression, Algebra.smul_def]; field_simp
    have hap : aevalAeval (C.x_coord A) (C.affine_y A) (b.auxiliary_variable_polynomial_transform A (s.σ.s B 0)) *
        aevalAeval (C.x_coord A) (C.affine_y A) (s.σ.bivariate_polynomial_1 b.exists_local_hypersurface_presentation (b.auxiliary_variable_polynomial_transform A) B) = r * z ^ n := by
      rw [mem_adjoint_orbit_approximation_1, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, h_arg_1849, h_arg_4264, dedekind_field_element, local_pair_coordinate, key,
        key, ← h_arg_13580]
      simp only [Algebra.smul_def, div_pow, mul_pow]
      field_simp
    rw [hb.exists_local_hypersurface_presentation A, ← h_loc_14038.laurent_aeval_eq_zero_iff, h.eqn, map_sum]
    calc _ = ∑ j ∈ Finset.range (n + 1), aeval (C.x_coord A) ((C.base_binary_polynomial A B).coeff j) * r ^ j * z ^ (n * n) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h_loc_20426 : z ^ (n * n) = z ^ (n * j) * z ^ (n * (n - j)) := by
            rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hj']
          rw [map_mul, map_mul, map_pow, aevalAeval_C, map_pow, ← h_arg_4264, map_mul, hap, h_loc_20426, mul_pow, ← pow_mul]
          ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

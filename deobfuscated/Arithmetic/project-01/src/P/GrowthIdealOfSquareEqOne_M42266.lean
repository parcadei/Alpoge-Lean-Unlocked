import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.CoordinateDerivativeOfSimpleRoot_M87072
import P.ThetaValueFactorization_M02744
import P.ReductionNeZeroOfEven_M89814
set_option autoImplicit false

theorem CanonicalHeights_1.P.growth_ideal_of_square_eq_one (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) : CanonicalHeights_1.matrix_height_bound_of_graded_vanishing := by
  intro g e W c ε θ dyadic_quadratic_valuation_bound R H hR ev tendsto_diagonal_of_uniform L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := NumberFieldIntegers_4.evaluation_field_hom e i
  choose ζ hζ h_loc_2791 using fun b : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R => NumberFieldIntegers_4.coordinate_derivative_of_simple_root e (by positivity : 0 < 2 * R ^ 2) (NumberFieldEmbeddings_1.relation_factor_pow_eq_one b)
  have integral_generator_mod_prime : ∀ b : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R, ComplexArithmetic.K.field_range_le_of_ratios_generate b = is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b) := fun b =>
    Prod.ext (funext fun i => by simp [ComplexArithmetic.K.field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three]) (funext fun i => by simp [ComplexArithmetic.K.field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three])
  have eq : ∀ b, κ * i (y b) = NumberFieldEmbeddings_1.complex_relation_coefficient b * ComplexArithmetic.K.EvenAutomorphicFunctionConditions W (ComplexArithmetic.K.field_range_le_of_ratios_generate b) := fun b =>
    (congrFun hy b).symm.trans (NumberFieldEmbeddings_1.theta_value_factorization dyadic_quadratic_valuation_bound.sg.1 b)
  have h_ne_zero_319 : κ ≠ 0 := fun q => ComplexArithmetic.K.Adj_101.reduction_ne_zero_of_even dyadic_quadratic_valuation_bound.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : ComplexArithmetic.K.EvenAutomorphicFunctionConditions W (ComplexArithmetic.K.field_range_le_of_ratios_generate b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [ComplexArithmetic.K.exi_110, ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) R)
  have val : ∀ b, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε θ ((1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three (σ.symm (σ b))) 0 = θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b) := fun b => by
    have p0 : is_dependent_over_set.exists_coordinate_slice_degree_lt_three (0 : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [is_dependent_over_set.exists_coordinate_slice_degree_lt_three]) (funext fun i => by simp [is_dependent_over_set.exists_coordinate_slice_degree_lt_three])
    have e0 : ε 0 = 1 := e.injective (by rw [dyadic_quadratic_valuation_bound.ex]; simp [ComplexArithmetic.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three b = is_dependent_over_set.exists_coordinate_slice_degree_lt_three b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : is_dependent_over_set.auxiliary_polynomial_substitution_1 0 (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b) = 0 := by simp [is_dependent_over_set.auxiliary_polynomial_substitution_1]
    rw [σ.symm_apply_apply, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, p0, e1, add_zero, e2, e0, one_mul]
  have hz : CanonicalHeights_1.ht (fun b => ζ b * θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)) ≤ H :=
    ((hk (Fin n × ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4) _ (fun p => is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε θ ((1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three (σ.symm p.1)) p.2) fun b => ζ b * θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (tendsto_diagonal_of_uniform n fun k => (1 / 4 : ℚ) • is_dependent_over_set.exists_coordinate_slice_degree_lt_three (σ.symm k))
  have hy' : CanonicalHeights_1.ht (j ∘ y) ≤ H := by
    rcases NumberFieldIntegers_4.exists_bounded_integral_realization e (y := j ∘ y) (z := fun b => ζ b * θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)) (c := c) h_ne_zero_319
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, h_loc_2791, integral_generator_mod_prime, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (is_dependent_over_set.exists_coordinate_slice_degree_lt_three b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith

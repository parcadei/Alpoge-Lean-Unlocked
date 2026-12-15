module
public import P.ScaledBallMeanLeIntegral_M76085
public import P.TraceEqRemainderCoeff_M72385
public import P.ResultantEqAlgebraNorm_M63384

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem Frame.plane_condition_aeval {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.plane_parametrization_condition y) (P : F[X][Y]) : η.plane_parametrization_condition (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.plane_parametrization_condition.exists_bivariate_remainder_of_degree_lt {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : PlaneFunctionFieldPresentation η.T y G) {u : K} (hu : η.plane_parametrization_condition u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.plane_parametrization_condition y := Frame.exists_homogeneous_representatives.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := trace_power_basis_expansion (K := F⟮η.T⟯) h.adjoin_plane_coordinates_eq_top u
  rw [h.monic_relation_over_simple_extension, h.monic.natDegree_map] at key
  have hw : ∀ j, η.plane_parametrization_condition (u * aevalAeval η.T y (shifted_polynomial G j)) := fun j =>
    IsIntegral.mul hu (Frame.plane_condition_aeval hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.polynomial_of_adjoin_element (u * aevalAeval η.T y (shifted_polynomial G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← aeval_adjoin_generator η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polynomial_operator_map, aeval_adjoin_generator, Frame.plane_parametrization_condition.trace_power_specialization (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem aeval_injective_of_transcendental_2 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) (A B : s.σ.Γ)

private theorem coordinate_data_of_field_condition (c : s.σ.Γ) : PlaneFunctionFieldPresentation (C.x_coord c) (C.affine_y c) (C.G c) :=
  (C.smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition

private theorem nat_degree_chart_polynomial (c : s.σ.Γ) : (C.G c).natDegree = s.σ.eight_times_genus_sub_one :=
  (C.smooth_coordinates_of_affine_open c).nat_degree_eq s.σ.two_le

theorem exists_bounded_bivariate_polynomial (j : Fin 3) :
    ∃ N, C.BoundedBivariateRepresentative A N (C.local_pair_coordinate A B j * C.regular_away_from_pole_criterion A) ∧ bivariate_total_degree_le_1 s.σ.eight_times_genus_sub_one N := by
  have hB : SmoothPlanePresentation _ _ _ := C.smooth_coordinates_of_affine_open B
  have hs : monomial_triple e (la B) j ∈ X.exists_etale_factorization_1 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.smooth_coordinates_of_affine_open A).exists_separable_polynomial_relation s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem BoundedBivariateRepresentative.plane_interpolation_bound {N N' : X.F[X][Y]} {u : X.K} (h : C.BoundedBivariateRepresentative A N u)
    (h' : C.BoundedBivariateRepresentative A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.coordinate_data_of_field_condition A).eq_zero_of_degree_lt_and_eval_zero ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.nat_degree_chart_polynomial A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem bounded_representative_mod_monic (N : X.F[X][Y]) :
    C.BoundedBivariateRepresentative A (N %ₘ C.G A) (aevalAeval (C.x_coord A) (C.affine_y A) N) := by
  have hp := C.coordinate_data_of_field_condition A
  refine ⟨?_, ?_⟩
  · rw [← C.nat_degree_chart_polynomial A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem monomial_quotient_formula : algebraMap X.K X.L (C.dedekind_field_element A B) =
    eval_bivariate_triple (fun i => algebraMap X.K X.L (monomial_triple e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) /
        algebraMap X.K X.L (monomial_triple e (la A) 0) ^ s.σ.eight_times_genus_sub_one := by
  rw [eval_bivariate_triple, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective),
    C.nat_degree_chart_polynomial B, derivative_map, ResidueFieldSpecialization.aeval_aeval_map_algebra_map, triple_invariant, ternary_expression, ← map_div₀, ← map_div₀,
    ← ResidueFieldSpecialization.algebra_map_aeval_aeval, dedekind_field_element, local_pair_coordinate, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem local_value_transformed_coordinate : (C.valuation_comparison_of_linear_forms (.inl A)).local_value_condition s.σ.eight_times_genus_sub_one (C.dedekind_field_element A B) := by
  refine Frame.local_value_of_order_bound X.exists_seq_lift_with_algebraic_extension X.L fun P => ?_
  have hA : SmoothPlanePresentation _ _ _ := C.smooth_coordinates_of_affine_open A
  have hB : SmoothPlanePresentation _ _ _ := C.smooth_coordinates_of_affine_open B
  have hmem := hB.eval_triple_mem_associated_space
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective),
    C.nat_degree_chart_polynomial B] at hmem
  have h2 := (hA.mem_translate_iff_constant_section s.σ.eight_times_genus_sub_one _).1 hmem
  rw [← C.monomial_quotient_formula A B, triple_invariant, ← map_div₀] at h2
  change algebraMap X.K X.L (C.dedekind_field_element A B) ∈
    galois_double_theta_translate ((s.σ.eight_times_genus_sub_one : ℤ) • (exists_monic_division_degree_bound X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inl A)).T))⁻) at h2
  set a := P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (C.valuation_comparison_of_linear_forms (.inl A)).T)
  have stable_subspace_of_commuting_span : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.dedekind_field_element A B)) 0 with h0 | h0
  · rw [h0, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (mem_divisor_space_iff_2 h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, local_order_eq_valuation_exponent] at h3
    rw [stable_subspace_of_commuting_span]
    linarith

theorem eq_resultant_of_coefficients {N : X.F[X][Y]} (hN : C.BoundedBivariateRepresentative A N (C.dedekind_field_element A B * C.regular_away_from_pole_criterion A)) :
    (-1) ^ s.σ.eight_times_genus_sub_one * (C.base_binary_polynomial A B).coeff 0 * C.scaled_ball_mean_le_integral A =
      resultant (C.G A) N s.σ.eight_times_genus_sub_one s.σ.eight_times_genus_sub_one := by
  have hp := C.coordinate_data_of_field_condition A
  have hreg : (C.valuation_comparison_of_linear_forms (.inl A)).plane_parametrization_condition (C.dedekind_field_element A B) := (C.local_value_transformed_coordinate A B).1
  have exists_weighted_homogeneous_monic_relation : (C.valuation_comparison_of_linear_forms (.inl A)).residue_degree_eq_finrank_of_surjective = s.σ.eight_times_genus_sub_one := by
    rw [comparison_degree_eq_mul, WeightedBasisData.polynomial_index_degree, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.x_coord A⟯ (C.dedekind_field_element A B) =
      (-1) ^ s.σ.eight_times_genus_sub_one * aeval (AdjoinSimple.gen X.F (C.x_coord A)) ((C.base_binary_polynomial A B).coeff 0) := by
    have := hreg.algebraic_root_basis_bound
    rw [exists_weighted_homogeneous_monic_relation] at this
    exact this
  have hres := hp.resultant_eq_algebra_norm N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.resultant_eq_algebra_norm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.nat_degree_chart_polynomial A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply aeval_injective_of_transcendental_2 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem aeval_ne_zero_of_invariant_specialization : C.scaled_ball_mean_le_integral A ≠ 0 := by
  intro h0
  have hp := C.coordinate_data_of_field_condition A
  have := hp.finite_dimensional_of_algebraic_subextension
  have hdisc := hp.resultant_eq_algebra_norm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.nat_degree_chart_polynomial A] at hdisc
  change aeval _ (C.scaled_ball_mean_le_integral A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.smooth_coordinates_of_affine_open A).local_factor_congruence.2.1 hdisc.symm

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

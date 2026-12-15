module
public import P.PlaneInterpolationBound_M27813
public import P.UnitIffIteratedDerivativeBound_M35832
public import P.IsCoprimeOfMapMonic_M62097
public import P.ExistsWeightedPolynomialRelation_M80024

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) {J : ℝ}
  (he : X.PrescribedLocalNorms J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem coprime_reduction_pair : C.CoprimeReductionData (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', minpoly_estimate, h_arg_9925, lie_bracket_eq_zero_of_ne, hA, hB, h_cont_47⟩ := C.exists_integral_tuple_of_valuation_bound l hl
  have valuation_algebra_map := C.eventual_prime_sum_estimate he hl (C.pair l).1 lie_bracket_eq_zero_of_ne hA
  have degree_weight_3 := C.eventual_prime_sum_estimate he hl (C.pair l).2 lie_bracket_eq_zero_of_ne hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.eight_times_genus_sub_one
  set derivation_eq_on_transcendence_basis := rat_func_derivation X.F X.x (X.place l hl).coord
  have h_loc_7203 : ∀ a, algebraMap X.K X.L (e a / derivation_eq_on_transcendence_basis ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ integral_span_submodule l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.valuation_eq_outside_set l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (monomial_triple e (la c) j / derivation_eq_on_transcendence_basis ^ 4) ∈ R.W ∧
      R.exists_surjective_residue_map_1 (algebraMap X.K X.L (monomial_triple e (la c) j / derivation_eq_on_transcendence_basis ^ 4)) = monomial_triple e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (monomial_triple e (la c) j / derivation_eq_on_transcendence_basis ^ 4) =
        labelled_family_value (fun a => algebraMap X.K X.L (e a / derivation_eq_on_transcendence_basis ^ 4)) (la c j) := by
      simp only [monomial_triple, labelled_family_value, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := ResidueFieldSpecialization.labelled_family_value_specialization h_loc_7203 (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => labelled_family_value f (la c j)) (funext fun a => (lie_bracket_eq_zero_of_ne a).symm)
  have h_ne_zero_861 : monomial_triple e' (la A) 0 ≠ 0 := hA.local_factor_congruence.1
  have height_cons_one_le_sum : R.induced_real_valuation (algebraMap X.K X.L (monomial_triple e (la A) 0 / derivation_eq_on_transcendence_basis ^ 4)) = 1 :=
    ResidueFieldSpecialization.residue_ne_zero_iff_valuation_one.1 (by rw [(hσ A 0).2]; exact h_ne_zero_861)
  have h_ne_zero_917 : derivation_eq_on_transcendence_basis ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at height_cons_one_le_sum
    exact zero_ne_one height_cons_one_le_sum
  have h_loc_12721 : ∀ j, algebraMap X.K X.L (C.local_pair_coordinate A B j) =
      algebraMap X.K X.L (monomial_triple e (la B) j / derivation_eq_on_transcendence_basis ^ 4) / algebraMap X.K X.L (monomial_triple e (la A) 0 / derivation_eq_on_transcendence_basis ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 h_ne_zero_917)]; rfl
  have log_height_rat_cast_le_1 : ∀ j, algebraMap X.K X.L (C.local_pair_coordinate A B j) ∈ R.W ∧
      R.exists_surjective_residue_map_1 (algebraMap X.K X.L (C.local_pair_coordinate A B j)) = monomial_triple e' (la B) j / monomial_triple e' (la A) 0 :=
    fun j => by
      rw [h_loc_12721, ← (hσ B j).2, ← (hσ A 0).2]
      exact ResidueFieldSpecialization.residue_factorization_div (hσ B j).1 height_cons_one_le_sum
  have h_loc_306 : R.induced_real_valuation (algebraMap X.K X.L (C.local_pair_coordinate A B 0)) = 1 :=
    ResidueFieldSpecialization.residue_ne_zero_iff_valuation_one.1 (by rw [(log_height_rat_cast_le_1 0).2]; exact div_ne_zero hB.local_factor_congruence.1 h_ne_zero_861)
  have h_loc_15804 : R.induced_real_valuation (algebraMap X.K X.L (rat_func_derivation X.F (C.x_coord A) (C.x_coord B))) = 1 := by
    have ht : Transcendental X.F (C.x_coord A) := C.normalized_coordinate_transcendental (.inl A)
    rw [map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L ht]
    refine valuation_algebra_map.isPrimitive.valuation_rat_func_derivation_eq_one degree_weight_3.isPrimitive.mem ?_
    rw [degree_weight_3.reduction_map_eq]
    exact hB.valuation_growth_of_transcendental
  have h_loc_17349 := C.left_integral_valuation_presentation he hl
  have h_le_8386 : (C.G A).natDegree = n := h_loc_17349.energy_gap_le_perturbed_norm_sq.natDegree_eq.trans ((C.finrank_normalized_coordinate (.inl A)).trans (mul_one _))
  have h_inj_5 : Function.Injective (mapRingHom (algebraMap R.base_valuation_subring X.exists_seq_lift_with_algebraic_extension)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨fib_100, h_mem_251⟩ := ResidueFieldSpecialization.exists_weighted_polynomial_relation (R := R) valuation_algebra_map.coeff_mem
  obtain ⟨tra_130, h_le_2615⟩ := ResidueFieldSpecialization.exists_weighted_polynomial_relation (R := R) degree_weight_3.coeff_mem
  have h_loc_21531 : fib_100.map (mapRingHom R.integer_to_subring) = minpoly_estimate := by
    ext j i
    rw [ResidueFieldSpecialization.coeff_map_residue_bivariate h_mem_251, valuation_algebra_map.reduce_coeff_coeff]
  have h_loc_9864 : tra_130.map (mapRingHom R.integer_to_subring) = h_arg_9925 := by
    ext j i
    rw [ResidueFieldSpecialization.coeff_map_residue_bivariate h_le_2615, degree_weight_3.reduce_coeff_coeff]
  have h_monic_3 : fib_100.Monic := monic_of_injective h_inj_5 (h_mem_251 ▸ h_loc_17349.energy_gap_le_perturbed_norm_sq.monic.map _)
  have h_loc_11708 : fib_100.natDegree = n := by
    rw [← natDegree_map_eq_of_injective h_inj_5, h_mem_251,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective), h_le_8386]
  have h_loc_9425 : minpoly_estimate.natDegree = n := by rw [← h_loc_21531, h_monic_3.natDegree_map, h_loc_11708]
  have h_loc_15489 : h_arg_9925.natDegree = n := by
    have e1 := hA.nat_degree_eq
    have e2 := hB.nat_degree_eq
    omega
  have mem_adjoint_orbit_approximation_1 : ∀ (c : s.σ.Γ) (Gc : R.base_valuation_subring[X][Y]) (period_function_space : (X.place l hl).constant_field[X][Y]),
      Gc.map (mapRingHom (algebraMap R.base_valuation_subring X.exists_seq_lift_with_algebraic_extension)) = (C.G c).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) →
      C.LocalPolynomialReduction hl c e' period_function_space → algebraMap X.K X.L (C.regular_away_from_pole_criterion c) ∈ R.W ∧
        R.exists_surjective_residue_map_1 (algebraMap X.K X.L (C.regular_away_from_pole_criterion c)) = aevalAeval (triple_invariant (monomial_triple e' (la c)))
          (ternary_expression (monomial_triple e' (la c))) (derivative (Gc.map (mapRingHom R.integer_to_subring))) := by
    intro c Gc period_function_space hco_100 rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.base_valuation_subring X.exists_seq_lift_with_algebraic_extension)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) := by
      rw [← derivative_map, hco_100, derivative_map]
    rw [LocalPolynomialData.regular_away_from_pole_criterion, ResidueFieldSpecialization.algebra_map_aeval_aeval_1 hd, ← rc.reduction_map_eq, ← rc.residue_factorization_eq_1,
      derivative_map]
    exact ResidueFieldSpecialization.residue_bivariate_eval rc.isPrimitive.mem rc.map_mem_reduction_ring _
  obtain ⟨h_mem_2162, h_loc_10295⟩ := mem_adjoint_orbit_approximation_1 A fib_100 minpoly_estimate h_mem_251 valuation_algebra_map
  obtain ⟨h_monic_25, h_arg_9494⟩ := mem_adjoint_orbit_approximation_1 B tra_130 h_arg_9925 h_le_2615 degree_weight_3
  rw [h_loc_21531] at h_loc_10295
  rw [h_loc_9864] at h_arg_9494
  have h_loc_18684 : algebraMap X.K X.L (C.dedekind_field_element A B) ∈ R.W := by
    rw [LocalPolynomialData.dedekind_field_element, map_mul, map_pow]
    exact mul_mem (pow_mem (log_height_rat_cast_le_1 0).1 _) h_monic_25
  have nonvanishing_on_closed_ball_of_preconnected : R.exists_surjective_residue_map_1 (algebraMap X.K X.L (C.dedekind_field_element A B)) =
      eval_bivariate_triple (monomial_triple e' (la B)) h_arg_9925 / monomial_triple e' (la A) 0 ^ n := by
    rw [LocalPolynomialData.dedekind_field_element, map_mul, map_pow, ResidueFieldSpecialization.reduction_mul_of_le_one (pow_mem (log_height_rat_cast_le_1 0).1 _) h_monic_25,
      ResidueFieldSpecialization.residue_map_pow, (log_height_rat_cast_le_1 0).2, h_arg_9494, eval_bivariate_triple, h_loc_15489, div_pow]
    ring
  have hbound := C.local_value_transformed_coordinate A B
  obtain ⟨N, h_le_8308, h_loc_15132⟩ := Frame.plane_parametrization_condition.exists_bivariate_remainder_of_degree_lt h_loc_17349.energy_gap_le_perturbed_norm_sq hbound.1
  rw [h_le_8386] at h_le_8308
  have h_loc_15193 : aevalAeval (C.x_coord A) (C.affine_y A) N = C.dedekind_field_element A B * C.regular_away_from_pole_criterion A := h_loc_15132
  have hdisc := C.eq_resultant_of_coefficients A B (N := N) ⟨h_le_8308, h_loc_15193⟩
  have h_loc_12515 : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (valuation_algebra_map.homogeneous_family_nonzero_chart.eval_mem_iff_coeffs_mem h_le_8308).1 (by rw [h_loc_15193, map_mul]; exact mul_mem h_loc_18684 h_mem_2162)
  obtain ⟨N', hN'⟩ := ResidueFieldSpecialization.exists_weighted_polynomial_relation (R := R) h_loc_12515
  have h_loc_2127 : eval_bivariate_triple (monomial_triple e' (la B)) h_arg_9925 / monomial_triple e' (la A) 0 ^ n *
      aevalAeval (triple_invariant (monomial_triple e' (la A))) (ternary_expression (monomial_triple e' (la A))) (derivative minpoly_estimate) =
      aevalAeval (triple_invariant (monomial_triple e' (la A))) (ternary_expression (monomial_triple e' (la A))) (N'.map (mapRingHom R.integer_to_subring)) := by
    have h3 : R.exists_surjective_residue_map_1 (algebraMap X.K X.L (aevalAeval (C.x_coord A) (C.affine_y A) N)) =
        aevalAeval (triple_invariant (monomial_triple e' (la A))) (ternary_expression (monomial_triple e' (la A))) (N'.map (mapRingHom R.integer_to_subring)) := by
      rw [ResidueFieldSpecialization.algebra_map_aeval_aeval_1 hN', (ResidueFieldSpecialization.residue_bivariate_eval valuation_algebra_map.isPrimitive.mem valuation_algebra_map.map_mem_reduction_ring N').2,
        valuation_algebra_map.reduction_map_eq, valuation_algebra_map.residue_factorization_eq_1]
    rw [← h3, h_loc_15193, map_mul, ResidueFieldSpecialization.reduction_mul_of_le_one h_loc_18684 h_mem_2162, nonvanishing_on_closed_ball_of_preconnected, h_loc_10295]
  have h_le_1293 : (N'.map (mapRingHom R.integer_to_subring)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective h_inj_5, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective)]
    exact natDegree_le_of_degree_le h_le_8308.le
  have h_loc_3033 := h_loc_17349.mem_finite_place_subring_iff hbound.1 h_loc_18684
  have h_mem_2280 : ∀ i, (((C.base_binary_polynomial A B).coeff 0).map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)).coeff i ∈ R.base_valuation_subring := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.integral_coeff_adjoin_relation h_loc_3033 0 i)
  obtain ⟨c', hc', h_le_3739⟩ := ResidueFieldSpecialization.exists_algebraic_polynomial_lift (R := R) h_mem_2280
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * outer_coeff n fib_100 = resultant fib_100 N' n n := by
    apply map_injective (algebraMap R.base_valuation_subring X.exists_seq_lift_with_algebraic_extension) Subtype.val_injective
    rw [hres, h_mem_251, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← outer_coeff_map,
      h_mem_251]
    rfl
  have h_loc_10306 : (-1) ^ n * c'.map R.integer_to_subring * outer_coeff n minpoly_estimate = resultant minpoly_estimate (N'.map (mapRingHom R.integer_to_subring)) n n := by
    have h := congrArg (Polynomial.map R.integer_to_subring) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← outer_coeff_map,
      h_loc_21531, hres] at h
    rwa [h_loc_21531] at h
  obtain ⟨hc0, h_mem_1902, hcop⟩ := SmoothPlanePresentation.resultant_derivative_bound hA hB h_loc_9425 h_cont_47 h_le_1293 h_loc_2127 h_loc_10306
  have hlc : ((-1) ^ n * c'.map R.integer_to_subring).coeff (n * n) ≠ 0 := by
    rw [← h_mem_1902, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have h_ne_zero_1132 : R.integer_to_subring (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).constant_field[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := ResidueFieldSpecialization.is_unit_of_residue_ne_zero_1 h_ne_zero_1132
  have h_loc_10395 : algebraMap X.F X.exists_seq_lift_with_algebraic_extension (((C.base_binary_polynomial A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.exists_seq_lift_with_algebraic_extension) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have h_loc_3417 : (c'.coeff (n * n) : X.exists_seq_lift_with_algebraic_extension) ≠ 0 := fun h =>
    h_ne_zero_1132 (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have h_ne_zero_1002 : ((C.base_binary_polynomial A B).coeff 0).coeff (n * n) ≠ 0 := fun h => h_loc_3417 (by rw [← h_loc_10395, h, map_zero])
  have h_le_3391 : ((C.base_binary_polynomial A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.nat_degree_relation_coeff_le 0
    have hη : (C.valuation_comparison_of_linear_forms (.inl A)).residue_degree_eq_finrank_of_surjective = n := (C.finrank_normalized_coordinate (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, wed_100⟩ : ∃ v : R.base_valuation_subring, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, wed_100])
    rw [h_le_3739]
    exact natDegree_map_le.trans h_le_3391
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans h_le_3391⟩, ⟨Polynomial.C v * c', outer_coeff n fib_100, hm, ?_, ?_, ?_⟩,
    fun j => (log_height_rat_cast_le_1 j).1, h_loc_306, h_loc_15804⟩
  · show (Polynomial.C (((C.base_binary_polynomial A B).coeff 0).coeff (n * n))⁻¹ * (C.base_binary_polynomial A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ h_ne_zero_1002]
  · refine is_coprime_of_map_monic R.integer_to_subring (fun a ha => ResidueFieldSpecialization.is_unit_of_residue_ne_zero_1 ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← outer_coeff_map, h_loc_21531]
    have hu' : IsUnit (R.integer_to_subring v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, wed_100, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.base_binary_polynomial A B).coeff 0).coeff (n * n))⁻¹ * (C.base_binary_polynomial A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, h_loc_10395]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val wed_100
  · rw [← outer_coeff_map, h_mem_251, outer_coeff_map]

end LocalPolynomialData

end w_arith.scalar_extension_condition_1

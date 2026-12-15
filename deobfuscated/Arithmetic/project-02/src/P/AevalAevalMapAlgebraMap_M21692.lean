module
public import P.NestedAevalEqMapEval_M35521
public import P.ExistsSeparatingIntegralElement_M71573
public import P.DegreeMapDomain_M53249
public import P.LocalFactorCongruence_M41602

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

theorem aeval_aeval_map_algebra_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem algebra_map_aeval_aeval {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem degree_pow_sub_monic_lt {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem labelled_family_value_specialization {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    labelled_family_value e la ∈ R.W ∧ R.exists_surjective_residue_map_1 (labelled_family_value e la) = labelled_family_value (fun a => R.exists_surjective_residue_map_1 (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.exists_surjective_residue_map_1 (m : L) = m := fun m => by
    have h := R.residue_factorization_eq_coordinate_hom (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold labelled_family_value
  rw [R.residue_sum fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.reduction_mul_of_le_one (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} {A : Isr_100 k L} {s : Fin 3 → L}

theorem specialization_place_condition.regular_at_of_specialization (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) {f : L} (hf : f ∈ galois_double_theta_translate A) {P : PadicComplexValuation k L}
    (hP : derivation_regular_at (A.mapDomain sp) (R.exists_surjective_residue_map_1 f) (sp P)) : derivation_regular_at A f P := by
  have h0 : R.exists_surjective_residue_map_1 f ≠ 0 := hP.local_factor_congruence
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (regular_at_iff_order_eq eq_zero_of_rat_mul_integral).2 (commuting_matrix_polynomial_relation.ord_eq_neg_divisor hf h0 ((regular_at_iff_order_eq h0).1 hP))

theorem specialization_place_condition.specialization_triple_invariant (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (hs : ∀ i, s i ∈ galois_double_theta_translate A)
    (hW : ∀ i, s i ∈ R.W) (hc : AnalyticGroupCoordinatesAtOne (A.mapDomain sp) fun i => R.exists_surjective_residue_map_1 (s i)) :
    AnalyticGroupCoordinatesAtOne A s ∧ ternary_expression s ∈ R.W ∧ R.exists_surjective_residue_map_1 (triple_invariant s) = triple_invariant (fun i => R.exists_surjective_residue_map_1 (s i)) ∧
      R.exists_surjective_residue_map_1 (ternary_expression s) = ternary_expression (fun i => R.exists_surjective_residue_map_1 (s i)) ∧
      R.IntegralDifferentialBasis (triple_invariant s) fun j : Fin (finrank k⟮triple_invariant s⟯ L) => ternary_expression s ^ (j : ℕ) := by
  have hc0 := hc.local_factor_congruence
  have h0 : R.induced_real_valuation (s 0) = 1 := R.residue_ne_zero_iff_valuation_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.residue_factorization_div (hW 1) h0
  obtain ⟨h_loc_1835, hyr⟩ := R.residue_factorization_div (hW 2) h0
  have h_loc_8048 : R.exists_surjective_residue_map_1 (triple_invariant s) = triple_invariant fun i => R.exists_surjective_residue_map_1 (s i) := hxr
  have h_loc_8511 : triple_invariant s ∈ R.W := hxW
  have h_mem_1319 : ternary_expression s ∈ R.W := h_loc_1835
  have h_loc_5085 : R.exists_surjective_residue_map_1 (ternary_expression s) = ternary_expression fun i => R.exists_surjective_residue_map_1 (s i) := hyr
  have eva_108 : ∀ i, R.exists_surjective_residue_map_1 (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have hme_109 : ∀ P, derivation_regular_at A (s 0) P ∨ derivation_regular_at A (s 1) P := fun P =>
    (hc.free (sp P)).imp (commuting_matrix_polynomial_relation.regular_at_of_specialization (hs 0)) (commuting_matrix_polynomial_relation.regular_at_of_specialization (hs 1))
  have trace_bound_of_entry_bounds : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 (triple_invariant s)) := h_loc_8048 ▸ hc.transcendental
  have entry_bound_and_exists_pullback : R.DegreePreservingParameter (triple_invariant s) := by
    refine ⟨h_loc_8511, trace_bound_of_entry_bounds, ?_⟩
    have h1 := hc.linear_independent_smul_generator
    have h2 : ((exists_monic_division_degree_bound k (s 1 / s 0))⁻).degree = finrank k⟮triple_invariant s⟯ L :=
      degree_eq_finrank (transcendental_of_growth trace_bound_of_entry_bounds)
    rw [negative_divisor_of_section_ratio (hs 0) (hs 1) (eva_108 0 hc0.1) (eva_108 1 hc0.2) hme_109, map_add, total_degree_pderiv_le_4, zero_add] at h2
    rw [degree_map_domain, ← h_loc_8048] at h1
    exact_mod_cast h1.trans h2
  have hfr := entry_bound_and_exists_pullback.lifted_power_basis h_mem_1319 (by rw [h_loc_8048, h_loc_5085]; exact hc.adjoin_eq_top_of_consecutive_orders)
  refine ⟨⟨hs, hme_109, transcendental_of_growth trace_bound_of_entry_bounds, ?_⟩, h_mem_1319, h_loc_8048, h_loc_5085, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮triple_invariant s⟯ (Set.range fun j : Fin (finrank k⟮triple_invariant s⟯ L) =>
      ternary_expression s ^ (j : ℕ)) := by
    rw [hfr.span_lifted_field_basis]
    trivial
  have hle : k⟮triple_invariant s⟯ ≤ adjoin k {triple_invariant s, ternary_expression s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem specialization_place_condition.exists_smooth_plane_lift [CharZero k] (commuting_matrix_polynomial_relation : R.specialization_place_condition sp)
    (hs : ∀ i, s i ∈ galois_double_theta_translate A) (hW : ∀ i, s i ∈ R.W) {minpoly_estimate : analytic_growth_bound_of_local_estimates[X][Y]}
    (hc : SmoothPlanePresentation (A.mapDomain sp) (fun i => R.exists_surjective_residue_map_1 (s i)) minpoly_estimate) :
    ∃ G : R.base_valuation_subring[X][Y], SmoothPlanePresentation A s (G.map (mapRingHom (algebraMap R.base_valuation_subring k))) ∧
      G.map (mapRingHom R.integer_to_subring) = minpoly_estimate ∧ R.SeparatingIntegralElement (triple_invariant s) ∧
      R.induced_real_valuation (aevalAeval (triple_invariant s) (ternary_expression s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, h_loc_1835, hxr, hyr, hfr⟩ := commuting_matrix_polynomial_relation.specialization_triple_invariant hs hW hc.toAnalyticGroupCoordinatesAtOne
  have exists_weighted_homogeneous_monic_relation : (minpoly_estimate.natDegree : ℤ) = A.degree := by rw [hc.nat_degree_eq, degree_map_domain]
  have hpos := hc.energy_gap_le_perturbed_norm_sq.nat_degree_pos_of_irreducible_dvd_monic
  obtain ⟨period_function_space, hne_106⟩ := hch.exists_smooth_plane_presentation_1 (by rw [← exists_weighted_homogeneous_monic_relation, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : period_function_space.natDegree = finrank k⟮triple_invariant s⟯ L := hne_106.energy_gap_le_perturbed_norm_sq.natDegree_eq
  have h_monic_17 : period_function_space.Monic := hne_106.energy_gap_le_perturbed_norm_sq.monic
  rw [← hn] at hfr
  have hq := degree_pow_sub_monic_lt h_monic_17
  have hqW : aevalAeval (triple_invariant s) (ternary_expression s) (X ^ period_function_space.natDegree - period_function_space) ∈ R.W := by
    rw [map_sub, hne_106.energy_gap_le_perturbed_norm_sq.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem h_loc_1835 _
  have hqc := (hfr.aeval_mem_iff_coeff_mem hq).1 hqW
  have hc0 : ∀ j i, (period_function_space.coeff j).coeff i ∈ R.base_valuation_subring := fun j i => by
    have h : period_function_space = X ^ period_function_space.natDegree - (X ^ period_function_space.natDegree - period_function_space) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := exists_lift_of_integral_coeffs hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.base_valuation_subring k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have h_measurable_43 : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ h_monic_17)
  have h_le_8386 : G.natDegree = period_function_space.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have exi_115 : aevalAeval (triple_invariant s) (ternary_expression s) G = aevalAeval (triple_invariant s) (ternary_expression s) period_function_space := by
    rw [← hG, aeval_aeval_map_algebra_map]
  have hxW := hfr.dedekind_data_2.mem
  have hres := R.residue_bivariate_eval hxW h_loc_1835 G
  have h_loc_1919 : G.map (mapRingHom R.integer_to_subring) = minpoly_estimate := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.energy_gap_le_perturbed_norm_sq.monic (h_measurable_43.map _) ?_ ?_
    · rw [← hc.energy_gap_le_perturbed_norm_sq.laurent_aeval_eq_zero_iff, ← hxr, ← hyr, ← hres.2, exi_115, hne_106.energy_gap_le_perturbed_norm_sq.aeval_eq_zero]
      simp
    · rw [h_measurable_43.natDegree_map, h_le_8386, hn, hc.energy_gap_le_perturbed_norm_sq.natDegree_eq, ← hxr, hfr.dedekind_data_2.finrank_eq]
  refine ⟨G, hG ▸ hne_106, h_loc_1919, hfr.dedekind_data_2.separating_integral_element hne_106.valuation_growth_of_transcendental (hxr ▸ hc.valuation_growth_of_transcendental), ?_⟩
  refine R.residue_ne_zero_iff_valuation_one.1 ?_
  rw [(R.residue_bivariate_eval hxW h_loc_1835 (derivative G)).2, ← derivative_map, h_loc_1919, hxr, hyr]
  exact hc.energy_gap_le_perturbed_norm_sq.derivative_ne_zero_iff.2 hc.valuation_growth_of_transcendental

theorem specialization_place_condition.residue_polynomial_map_2 (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.base_valuation_subring[X][Y]} (hG : SmoothPlanePresentation A s (G.map (mapRingHom (algebraMap R.base_valuation_subring k))))
    (hc : SmoothPlanePresentation (A.mapDomain sp) (fun i => R.exists_surjective_residue_map_1 (s i)) (G.map (mapRingHom R.integer_to_subring))) {P : PadicComplexValuation k L}
    (hP : iterated_derivative_bound (triple_invariant fun i => R.exists_surjective_residue_map_1 (s i)) (ternary_expression fun i => R.exists_surjective_residue_map_1 (s i))
      (G.map (mapRingHom R.integer_to_subring)) (sp P)) :
    iterated_derivative_bound (triple_invariant s) (ternary_expression s) (G.map (mapRingHom (algebraMap R.base_valuation_subring k))) P := by
  have hc0 := hc.local_factor_congruence
  have h0 : R.induced_real_valuation (s 0) = 1 := R.residue_ne_zero_iff_valuation_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.residue_factorization_div (hW 1) h0
  obtain ⟨h_loc_1835, hyr⟩ := R.residue_factorization_div (hW 2) h0
  have h_loc_8511 : triple_invariant s ∈ R.W := hxW
  have h_mem_1319 : ternary_expression s ∈ R.W := h_loc_1835
  have h_loc_8048 : R.exists_surjective_residue_map_1 (triple_invariant s) = triple_invariant fun i => R.exists_surjective_residue_map_1 (s i) := hxr
  have h_loc_5085 : R.exists_surjective_residue_map_1 (ternary_expression s) = ternary_expression fun i => R.exists_surjective_residue_map_1 (s i) := hyr
  have h_loc_16444 : (G.map (mapRingHom R.integer_to_subring)).natDegree =
      (G.map (mapRingHom (algebraMap R.base_valuation_subring k))).natDegree := by
    have h1 := hc.nat_degree_eq
    rw [degree_map_domain] at h1
    exact_mod_cast h1.trans hG.nat_degree_eq.symm
  have has_deriv_at_radial_eval := R.residue_bivariate_eval h_loc_8511 h_mem_1319 (derivative G)
  have hres : R.exists_surjective_residue_map_1 (eval_bivariate_triple s (G.map (mapRingHom (algebraMap R.base_valuation_subring k)))) =
      eval_bivariate_triple (fun i => R.exists_surjective_residue_map_1 (s i)) (G.map (mapRingHom R.integer_to_subring)) := by
    unfold eval_bivariate_triple
    rw [derivative_map, aeval_aeval_map_algebra_map, R.reduction_mul_of_le_one (pow_mem (hW 0) _) has_deriv_at_radial_eval.1, R.residue_map_pow,
      has_deriv_at_radial_eval.2, derivative_map, h_loc_16444, h_loc_8048, h_loc_5085]
  rw [← hG.triple_derivative_iff]
  rw [← hc.triple_derivative_iff] at hP
  refine commuting_matrix_polynomial_relation.regular_at_of_specialization hG.eval_triple_mem_associated_space ?_
  rw [hres, Finsupp.mapDomain_smul, ← h_loc_16444]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem specialization_place_condition.smooth_plane_presentation_reduction [CharZero k] (commuting_matrix_polynomial_relation : R.specialization_place_condition sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ galois_double_theta_translate A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {minpoly_estimate : analytic_growth_bound_of_local_estimates[X][Y]}
    (hc : SmoothPlanePresentation (A.mapDomain sp) (fun i => R.exists_surjective_residue_map_1 (algebraMap K L (s i))) minpoly_estimate) :
    ∃ G : F[X][Y], SmoothPlanePresentation A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.constant_growth_data (algebraMap F k ((G.coeff j).coeff i)) = (minpoly_estimate.coeff j).coeff i) ∧
      (R.IntegralDifferentialBasis (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.SeparatingIntegralElement (algebraMap K L (s 1 / s 0)) ∧
      R.induced_real_valuation (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, h_loc_1919, hprim, wed_100⟩ := commuting_matrix_polynomial_relation.exists_smooth_plane_lift hs hW hc
  obtain ⟨-, h_loc_1835, -, -, hfr⟩ := commuting_matrix_polynomial_relation.specialization_triple_invariant hs hW hc.toAnalyticGroupCoordinatesAtOne
  obtain ⟨BoundedAnalyticChart, h_loc_16545⟩ : ∃ BoundedAnalyticChart, G.map (mapRingHom (algebraMap R.base_valuation_subring k)) = BoundedAnalyticChart := ⟨_, rfl⟩
  rw [h_loc_16545] at hG
  have hx : algebraMap K L (s 1 / s 0) = triple_invariant fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = ternary_expression fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have h_monic_17 : BoundedAnalyticChart.Monic := hG.energy_gap_le_perturbed_norm_sq.monic
  have mat_106 : PlaneFunctionFieldPresentation (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) BoundedAnalyticChart := by
    rw [hx, hy]
    exact hG.energy_gap_le_perturbed_norm_sq
  have h_loc_12983 : R.IntegralDifferentialBasis (algebraMap K L (s 1 / s 0))
      fun j : Fin BoundedAnalyticChart.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.energy_gap_le_perturbed_norm_sq.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := h_loc_12983.aeval_aeval_vanish_descent F (degree_pow_sub_monic_lt h_monic_17)
    (f := (s 2 / s 0) ^ BoundedAnalyticChart.natDegree)
    (by rw [map_sub, mat_106.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ BoundedAnalyticChart.natDegree - q₀).map (mapRingHom (algebraMap F k)) = BoundedAnalyticChart := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have exists_weighted_homogeneous_monic_relation : (X ^ BoundedAnalyticChart.natDegree - q₀).natDegree = BoundedAnalyticChart.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have h_loc_16179 : ∀ j i, algebraMap F k (((X ^ BoundedAnalyticChart.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans h_loc_16545.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ BoundedAnalyticChart.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ h_loc_1835, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, h_loc_16179]
    exact ((G.coeff j).coeff i).2
  · rw [h_loc_16179, constant_growth_eq_integer_map, ← h_loc_1919]
    simp only [coeff_map, coe_mapRingHom]
  · rw [exists_weighted_homogeneous_monic_relation]
    exact h_loc_12983
  · rw [algebra_map_aeval_aeval, hx, hy, ← aeval_aeval_map_algebra_map (B := k), ← derivative_map, hG₀, ← h_loc_16545,
      derivative_map, aeval_aeval_map_algebra_map]
    exact wed_100

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1

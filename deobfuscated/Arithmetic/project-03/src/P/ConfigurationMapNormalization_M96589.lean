module
public import P.LocalFactorCongruence_M51870
public import P.CoeffLeDegreeOfNonneg_M60464

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [Mie_100 k L]

private theorem order_at_place_le_degree_sub_one {U V : L} {G : k[X][Y]} (mat_106 : PlaneFunctionFieldPresentation U V G) {P : PadicComplexValuation k L}
    (hU : P.1 U ≤ 1) : order_at_place k U P ≤ G.natDegree - 1 := by
  have hs := PadicComplexValuation.from_spec_eval_of_is_affine_open P hU
  have eq_zero_of_rat_mul_integral : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    mat_106.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.valuation_pow_degree_le_of_total_degree_le (U - algebraMap k L (P.ev U)) := (P.valuation_factor_pos_of_finite eq_zero_of_rat_mul_integral).2 hs
  have hle := order_sub_const_le_finrank mat_106.transcendental P (P.ev U)
  rw [← mat_106.natDegree_eq] at hle
  have h_loc_11950 := (valuation_derivative_eq_sub_one P eq_zero_of_rat_mul_integral (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at h_loc_11950
  rw [order_at_place, h_loc_11950]
  omega

private theorem power_span_clear_derivative_denominator {U V : L} {G : k[X][Y]} (mat_106 : PlaneFunctionFieldPresentation U V G) (hsep : valuation_tuple_condition k U)
    (hd : bivariate_total_degree_le_1 G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ power_span_1 k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      galois_double_theta_translate ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (exists_monic_division_degree_bound k U)⁻) := by
  set n := G.natDegree
  set PolynomialMatrixConditions := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := mat_106.nat_degree_pos_of_irreducible_dvd_monic
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | log_height_linear_family
  · rw [zero_mul]
    exact zero_mem _
  have h_loc_10578 : U ≠ 0 := by
    rintro rfl
    exact mat_106.transcendental isAlgebraic_zero
  have hV := mem_closure_double_theta_translate h_loc_10578 mat_106.monic hd mat_106.aeval_eq_zero
  have h_loc_23519 := Finsupp.le_def.1 ((mem_divisor_space_iff_1 hG).1 (aeval_aeval_mem_divisor_space h_loc_10578 hV hd.derivative_coeff_bound))
  have h_loc_425 := Finsupp.le_def.1 ((mem_divisor_space_iff_1 log_height_linear_family).1 hh)
  rw [mem_divisor_space_iff_1 (mul_ne_zero log_height_linear_family (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := h_loc_425 P
  have a2 := h_loc_23519 P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, local_order_eq_valuation_exponent, valuation_expansion_eq hsep] at a1 a2 ⊢
  rw [P.valuation_exponent_mul log_height_linear_family (pow_ne_zero _ hG), ← zpow_natCast, P.valuation_exponent_zpow_1]
  have hneg : (exists_monic_division_degree_bound k U)⁻ P = max (-P.valuation_pow_degree_le_of_total_degree_le U) 0 := by
    rw [← local_order_eq_valuation_exponent (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have first_period_eq : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le U := (P.valuation_exponent_nonneg U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := valuation_le_one_of_monic P mat_106.monic mat_106.aeval_eq_zero hU
    have hlo_167 := bivariate_evaluation_valuation_le_one P hU hV' (derivative G)
    have h_le_351 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le PolynomialMatrixConditions := (P.valuation_exponent_nonneg _).2 hlo_167
    by_cases hlo_168 : P.1 PolynomialMatrixConditions = 1
    · have h0 := iterated_derivative_bound.order_at_place_eq_zero ⟨hU, hlo_168⟩ mat_106.monic mat_106.aeval_eq_zero mat_106.adjoin_eq_top_of_consecutive_orders
      rw [h0] at a1
      nlinarith [mul_nonneg first_period_eq h_le_351]
    · have h_le_7411 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le PolynomialMatrixConditions := (P.valuation_factor_pos_of_finite hG).2 (lt_of_le_of_ne hlo_167 hlo_168)
      have hdx := order_at_place_le_degree_sub_one mat_106 hU
      have h_mem_663 : order_at_place k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h_mem_663 hm0, mul_le_mul_of_nonneg_left h_le_7411 first_period_eq]
  · have h_lt_634 : P.valuation_pow_degree_le_of_total_degree_le U < 0 := lt_of_not_ge (mt (P.valuation_exponent_nonneg U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (valuation_derivative_eq_sub_one P h_loc_10578 (Int.cast_ne_zero.2 h_lt_634.ne)).2
    change order_at_place k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg first_period_eq a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.valuation_pow_degree_le_of_total_degree_le U by omega)]

end Local

namespace ApproximateRootTranslations

variable {g d : ℕ} {X : ApproximateRootTranslations g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem triple_invariant_map (f : Fin 3 → X.K) :
    triple_invariant (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (triple_invariant f) := by
  simp [triple_invariant]

omit [Fintype α] in
private theorem map_ternary_expression (f : Fin 3 → X.K) :
    ternary_expression (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (ternary_expression f) := by
  simp [ternary_expression]

private theorem aeval_aeval_map_1 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem labelled_polynomial_condition.configuration_map_normalization (h : X.labelled_polynomial_condition e la G) :
    PlaneFunctionFieldPresentation (algebraMap X.K X.L (triple_invariant (monomial_triple e la))) (algebraMap X.K X.L (ternary_expression (monomial_triple e la)))
      (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) ∧
    valuation_tuple_condition X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (triple_invariant (monomial_triple e la))) ∧
    bivariate_total_degree_le_1 (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) := by
  have h' : SmoothPlanePresentation _ _ _ := h
  have h1 := h'.energy_gap_le_perturbed_norm_sq
  have h2 := h'.valuation_growth_of_transcendental
  rw [triple_invariant_map, map_ternary_expression] at h1
  rw [triple_invariant_map] at h2
  exact ⟨h1, h2, h'.degree_condition_2⟩

theorem labelled_polynomial_condition.ternary_monomial_estimate (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.exists_etale_factorization_1 k) :
    ∃ N, X.ReducedPolynomialRepresentative (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G k s N := by
  have : CharZero X.exists_seq_lift_with_algebraic_extension := charZero_of_injective_algebraMap (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective
  obtain ⟨mat_106, hsep, hd⟩ := h.configuration_map_normalization
  obtain ⟨-, hne_106, hD0⟩ := h.local_factor_congruence
  set u := triple_invariant (monomial_triple e la)
  set v := ternary_expression (monomial_triple e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) :=
    Polynomial.map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.nat_degree_eq hg]
  have h_loc_7876 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, aeval_aeval_map_1]
  have h_loc_6360 := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental
  have hdu := map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L X.transcendental u
  have hh := (mem_power_span_iff_change_parameter h_loc_6360 hsep k _).1 (symmetric_product_mem_polynomial_space.1 hs)
  have hw := power_span_clear_derivative_denominator mat_106 hsep hd (by rw [h_loc_7876]; exact (_root_.map_ne_zero _).2 hne_106) hk hh
  obtain ⟨q, hq, h_loc_3709, h_loc_5649⟩ := mat_106.exists_bivariate_remainder_of_degree_lt hd hsep hw
  rw [hn] at h_loc_3709 h_loc_5649
  have analytic_bound_of_normalizer_reduction : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := mat_106.frobenius_substitution_bound (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / rat_func_derivation X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← h_loc_5649, h_loc_7876, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (bivariate_total_degree_le_1.matrix_bound_of_split_map (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective (hN ▸ h_loc_3709)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, analytic_bound_of_normalizer_reduction, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem labelled_polynomial_condition.triple_invariant_derivative_bound (h : X.labelled_polynomial_condition e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.ReducedPolynomialRepresentative (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G k s N) (hs : s ≠ 0)
    {P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L}
    (hP : iterated_derivative_bound (algebraMap X.K X.L (triple_invariant (monomial_triple e la))) (algebraMap X.K X.L (ternary_expression (monomial_triple e la)))
      (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))) P) :
    0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L s) + k * order_at_place X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L X.x) P := by
  obtain ⟨mat_106, hsep, -⟩ := h.configuration_map_normalization
  have h_loc_6360 := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L X.transcendental, ← aeval_aeval_map_1, ← aeval_aeval_map_1,
    ← derivative_map] at e1
  set PolynomialMatrixConditions := aevalAeval (algebraMap X.K X.L (triple_invariant (monomial_triple e la)))
    (algebraMap X.K X.L (ternary_expression (monomial_triple e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))))
  have hP2 : P.1 PolynomialMatrixConditions = 1 := hP.2
  have h_loc_7876 : P.valuation_pow_degree_le_of_total_degree_le PolynomialMatrixConditions = 0 := by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hP2]
  have h_loc_22341 : PolynomialMatrixConditions ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * PolynomialMatrixConditions ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ h_loc_22341)
  rw [← e1] at hr
  have o := congrArg P.valuation_pow_degree_le_of_total_degree_le e1
  rw [P.valuation_exponent_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.valuation_exponent_mul ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ h_loc_22341), ← zpow_natCast, P.valuation_exponent_zpow_1, ← zpow_natCast, P.valuation_exponent_zpow_1, h_loc_7876] at o
  have h_loc_4955 := (P.valuation_exponent_nonneg _).2 (bivariate_evaluation_valuation_le_one P hP.1
    (valuation_le_one_of_monic P mat_106.monic mat_106.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))))
  have hU := iterated_derivative_bound.order_at_place_eq_zero hP mat_106.monic mat_106.aeval_eq_zero mat_106.adjoin_eq_top_of_consecutive_orders
  have log_height_add_le_of_finrank_le := congrArg (· P) (relative_derivation_change h_loc_6360 hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, local_order_eq_valuation_exponent, valuation_expansion_eq h_loc_6360, valuation_expansion_eq hsep, hU] at log_height_add_le_of_finrank_le
  have hD : P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L X.x) (algebraMap X.K X.L (triple_invariant (monomial_triple e la)))) =
      -order_at_place X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem reduced_representative_comparison (h : X.labelled_polynomial_condition e la G) (h' : X.labelled_polynomial_condition e la' G')
    (hcov : X.field_coordinate_relations e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.ReducedPolynomialRepresentative (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G k s N)
    (hN' : X.ReducedPolynomialRepresentative (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) G' k s N') : s ∈ X.exists_etale_factorization_1 k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have h_loc_6360 := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L X.transcendental
  rw [symmetric_product_mem_polynomial_space, power_span_1, mem_divisor_space_iff_1 ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    local_order_eq_valuation_exponent, valuation_expansion_eq h_loc_6360]
  rcases hcov P with hP | hP
  · exact h.triple_invariant_derivative_bound hN hs hP
  · exact h'.triple_invariant_derivative_bound hN' hs hP

omit [Fintype α] in
theorem exists_scalar_of_section_ratios (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.exists_etale_factorization_1 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.exists_etale_factorization_1 4) : ∃ t : X.F, s = t • s₀ := by
  have hlo_136 := span_mapped_basis_eq_power_span (k := X.exists_seq_lift_with_algebraic_extension) (L := X.L) X.transcendental he
  have exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry X.exists_seq_lift_with_algebraic_extension X.L : ℤ) ≤ X.polarization_single_add_sub.degree := by
    rw [polarization_degree hg, X.integral_basis_comparison]
    omega
  set f := s / s₀
  have finite_place_sum_of_projective_image : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have h_loc_23654 (P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L) : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
    obtain ⟨ε, hε, hε0, h_loc_9311⟩ := exists_prescribed_valuations_1 exists_weighted_homogeneous_monic_relation {P}
    have h_loc_21274 := h_loc_9311 P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ galois_double_theta_translate (X.polarization_single_add_sub - field_range_le_of_ratios_generate P) := by
      by_contra! szp_100
      have hle : galois_double_theta_translate X.polarization_single_add_sub ≤ galois_double_theta_translate (X.polarization_single_add_sub - field_range_le_of_ratios_generate P) := by
        change power_span_1 _ _ 4 ≤ _
        rw [← hlo_136]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 szp_100)
      have := Finsupp.le_def.1 ((mem_divisor_space_iff_1 hε0).1 (hle hε)) P
      simp [local_order_eq_valuation_exponent, h_loc_21274] at this
    have hmem : algebraMap X.K X.L (e a) ∈ galois_double_theta_translate X.polarization_single_add_sub := by
      change _ ∈ power_span_1 _ _ 4
      rw [← hlo_136]
      exact Submodule.subset_span ⟨a, rfl⟩
    have h_ne_zero_280 : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have h_loc_7203 : P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (e a)) ≤ -X.polarization_single_add_sub P := by
      by_contra! hlt
      apply ha
      rw [mem_divisor_space_iff_1 h_ne_zero_280, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((mem_divisor_space_iff_1 h_ne_zero_280).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          local_order_eq_valuation_exponent, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          local_order_eq_valuation_exponent] at this ⊢
        have exists_ad_nilpotent_eigenvector_of_row_pairings : (field_range_le_of_ratios_generate P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have height_bound_prod : algebraMap X.K X.L (f * e a) ∈ galois_double_theta_translate X.polarization_single_add_sub := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have h_le_4646 : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at height_bound_prod
    have := Finsupp.le_def.1 ((mem_divisor_space_iff_1 (mul_ne_zero h_le_4646 h_ne_zero_280)).1 height_bound_prod) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, local_order_eq_valuation_exponent,
      P.valuation_exponent_mul h_le_4646 h_ne_zero_280] at this
    omega
  have h_loc_17015 : exists_monic_division_degree_bound X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L f) = 0 :=
    (eq_of_le_of_degree_le (Finsupp.le_def.2 fun P => by simpa [local_order_eq_valuation_exponent] using h_loc_23654 P)
      (by rw [total_degree_pderiv_le_4]; simp)).symm
  obtain ⟨c, hc⟩ := degree_eq_zero_iff_constant.1 h_loc_17015
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine mem_span_of_map_mem_span_1 (k := X.exists_seq_lift_with_algebraic_extension) (L := X.L) ?_
    have hc1 : algebraMap X.exists_seq_lift_with_algebraic_extension X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [finite_place_sum_of_projective_image, ← ht, smul_one_mul]⟩

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1

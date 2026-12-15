import P.AnalyticComparisonOnClosure_M77021
import P.FiniteIndexSpanOfCoordinateMap_M49224
import P.PolynomialArithmeticOfAuxiliaryConditi_M42248

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MultivariatePolynomialRelations
open Matrix Complex SiegelGeometry Filter Topology Metric MvPolynomial is_admissible_matrix.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open differentiable_function_integral_estimate (witt_coordinate_lift_condition period_matrix_condition Ari_100 rep_top_eq_smul square_corner_number_field_polynomial_condition number_field_degree_condition)
open differentiable_function_integral_estimate.S (ad chart_linear_comp_eq_transition reduced_period_matrix_mono)
open PolynomialMatrix_4 (E ContainsSpecialLinear_1 Le)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

theorem theta_translate_eq_exp_mul {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (T : WittCoordinateLift (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [dist_le_of_observable_family_close.θ, monomial_formula_reindex]
theorem valuation_growth_matrix_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (X : is_admissible_matrix.B.BlockMatrixModel) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (WittCoordinateLift (g + r))} (hV : PolynomialMatrix_4.is_relative_polynomial_zero_locus (theta_coordinate_value_pow_four_transform g r) D.θ Set.univ R V) {γ : GermExpressionBound (g + r)}
    (hγ : laurent_series_compatible γ) (Z : FilteredRationalSection g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ arithmeticAction_1 γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k shifted_commutator_sandwich_eq_zero mul_106 using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (mul_106 P).aeval _ fun i => isHomogeneous_monomial 1 (power_growth_estimate_of_le_pow i)
  choose f f1 f2 using fun P : 𝒢 => X.exists_homogeneous_polynomial_representative hM hd (admissible_inv l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (shifted_commutator_sandwich_eq_zero P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := inverse_action_action G l (admissible_inv l hγ) hT
  rw [inv_inv] at e
  have map_ring_bifiltration_exp_mul_exp : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (arithmeticAction_1 γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, eval_bind_2, theta_translate_eq_exp_mul]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, is_admissible_matrix.C.eval_monomial_eq_coeff_mul, one_mul, sub_eq_zero, map_ring_bifiltration_exp_mul_exp]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨arithmeticAction_1 γ⁻¹.1 T, ⟨matrix_action_mem_of_maps_le G l (admissible_inv l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [inverse_action_action G l hγ a.1]
    exact a.2 P.1 P.2

theorem constant_coeff_pos_of_quadratic {R : ℕ} (hR : ContainsSpecialLinear_1 R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem exists_germ_transform (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) {R : ℕ} (hR : ContainsSpecialLinear_1 R) (h : g ≤ R) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∃ γ : GermExpressionBound (g + r), laurent_series_compatible γ ∧ witt_coordinate_lift_condition (arithmeticAction_1 γ.1 T) ∧ period_matrix_bound_3 (1 / E 1 R) (arithmeticAction_1 γ.1 T) :=
  (is_admissible_matrix.period_coordinate_list.hypersurface_polynomial_bound G.f.matrix_nondegenerate l.scalar_field_condition l.group_field_condition l.continuous_group_condition weighted_product_pos_and_bound hT).imp fun _ a => ⟨a.1, a.2, a.2.1, valuation_family_coefficient_transfer (constant_coeff_pos_of_quadratic hR)
    (one_div_le_one_div_of_le (by unfold SiegelGeometry.N.dist_le_of_rare_residue_error; positivity) (Nat.cast_le.2 (reduced_period_matrix_mono hR h))) ((weighted_product_pos_and_bound g).2 _ a.2.2.1), a.2.2.2⟩
theorem submodule_indices_lt {n : ℕ} (U : Set (upper_half_plane_relation n ℂ)) (T : WittCoordinateLift n) : finite_evaluation_comparison U T < 4 * (n * n) + 1 ∧ matrix_comparison_of_valuative_condition U T < 4 * (n * n) + 1 := by
  have tendsto_inv_pow_at_top_zero : finite_evaluation_comparison U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : matrix_comparison_of_valuative_condition U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem lev_100 {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem dyadic_arithmetic_bound (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem root_bound_of_power_product (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem factorial_growth_estimate_1 {R n M i x r e m c B ι : ℕ} (hR : ContainsSpecialLinear_1 R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      matrices_over_subring ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [matrices_over_subring]
  have mu := @differentiable_function_integral_estimate.S.exists_bounded_conjugate_cocharacter
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .exists_exponential_counting_parameters
  have polynomial_bound_by_sixth_power : ∀ {k}, Le 0 (E k R) 3 := .exists_exponential_counting_parameters
  have eight_mul_sq_le_add_three_cube : ∀ {k}, Le 0 (E k R) 4 := .exists_exponential_counting_parameters
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).hei_100 hn
  have coordinate_transform : ∀ {k}, Le 4 (E k R) B := ((ad (mu eight_mul_sq_le_add_three_cube (mu cn cn)) n1).hei_100 hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).hei_100 hι.le).mono (by norm_num)
  have submodule_size_bound := ((PolynomialMatrix_4.refinement_mono_left (PolynomialMatrix_4.con_101 hR ((ad ci (Le.exists_exponential_counting_parameters (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (PolynomialMatrix_4.matrix_diff_mono _ (PolynomialMatrix_4.con_101 hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu eight_mul_sq_le_add_three_cube (A hM))) (mu (ad (ad coordinate_transform coordinate_transform) n1) polynomial_bound_by_sixth_power))
      (mu (ad (Le.measure_singleton_eq_zero (j := 0) hm) n1) (A he))) ci) (Le.measure_singleton_eq_zero (j := 0) (PolynomialMatrix_4.exp_bound_mono (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (PolynomialMatrix_4.growth_succ_1 12 R).ge
  have complex_of_rooted_direction_system : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).hei_100 hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).norm_group_error_le (chart_linear_comp_eq_transition (mu eight_mul_sq_le_add_three_cube (A hM)) (mu complex_of_rooted_direction_system (A hi)))).hei_100 hc).mono (by norm_num)
  exact (PolynomialMatrix_4.con_101 hR ((mu (mu (mu (mu cg (chart_linear_comp_eq_transition (A hi) complex_of_rooted_direction_system)) (mu coordinate_transform coordinate_transform)) (Le.measure_singleton_eq_zero (j := 0) submodule_size_bound)) (ad (A le_rfl) polynomial_bound_by_sixth_power)).mono
    (by norm_num))).trans (PolynomialMatrix_4.exp_bound_mono (by norm_num) R)

attribute [local irreducible] matrices_over_subring

theorem submodule_bound_of_dedekind_norm (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (cn : period_matrix_condition) {κ₁ κ₂ κ₃ : ℕ} (al : indexed_infinite_place_condition κ₁)
    (ju : theta_locus_of_section_curve_growth κ₂) (tendsto_diagonal_of_uniform : archimedean_degree_condition κ₃) (ms : quartic_theta_matrix_submodule_condition) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : number_field_degree_condition :=
    fun g M lv r 𝔲 D R exists_common_period_mod_ideal g₁ r₁ e V gg rr e0 projection_relations_vanish cut s hs' n N S exists_symplectic_action_with_shift h1 h2 h3 => by
  classical
  have height_succ_le_pow_two : Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨exists_common_period_mod_ideal, -, f2, exists_unit_intertwiner_2⟩ := exists_common_period_mod_ideal
  have hg := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).good
  obtain ⟨m1, dot_product_singleton_words⟩ := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).pure.1.1.le
  have hR : ContainsSpecialLinear_1 R := lv.indexed_integral_expression.mono (m1.trans exists_common_period_mod_ideal.1)
  have directional_data_of_sequence : g ≤ R := le_self_add.trans exists_common_period_mod_ideal.2
  have rR : r ≤ R := le_add_self.trans exists_common_period_mod_ideal.2
  have has_prescribed_valuation_weights_1 : R + R ≤ E 1 R := PolynomialMatrix_4.valuation_comparison_of_relations hR (Le.add (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace tendsto_diagonal_of_uniform := tendsto_diagonal_of_uniform g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V := cut.ofl_100 subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1
  have X := exists_block_matrix_of_scale_conditions G l b
  have combine_algebra_blocks := b.adm_100 g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, h_ne_zero_969, hΓ⟩ := X.exists_bounded_laurent_representatives (g := g) (r := r) lv.1 hd
  have s2 := (b.matrix_admissibility g r M _ _ hg 𝔲 D).2
  choose Z₀ map_zeta_ratio_inv_action determinant_product_equations_of_fintype using is_admissible_matrix.C.mem_polynomial_atlas_of_nonzero (g := g) (M := M) D.symm
  have weighted_projectors_mul_inverse := exists_bounded_polynomial_translate (g := g) G l D.symm exists_unit_intertwiner_2 g₁ r₁
  obtain ⟨m, mem_theta_addition_law_iff, ms⟩ : ∃ m ≤ E 11 R, rational_section_bound (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (constant_coeff_pos_of_quadratic hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans directional_data_of_sequence) directional_data_of_sequence).trans has_prescribed_valuation_weights_1)
      ((Nat.add_le_add (rr.trans rR) rR).trans has_prescribed_valuation_weights_1) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (PolynomialMatrix_4.exp_iterate_add 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : WittCoordinateLift (g₁ + g + (r₁ + r))), finite_evaluation_comparison U T < B ∧ matrix_comparison_of_valuative_condition U T < B := eB ▸ submodule_indices_lt
  have h_loc_9411 : ∀ γ : Γ.filter laurent_series_compatible, laurent_series_compatible γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z unit_equation_ratio_height_le int_109 using fun (γ : Γ.filter laurent_series_compatible) (o : analytic_index_space r → FiniteRelationWitnesses g M) => filtered_section_laurent_action G l X lv.1 hd combine_algebra_blocks (Z₀ o) (h_loc_9411 γ)
  obtain ⟨γ₁, r1, -, r2⟩ := exists_germ_transform G l weighted_product_pos_and_bound hR (gg.trans directional_data_of_sequence) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = matrices_over_subring (Fintype.card (transform_bivariate (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter laurent_series_compatible × (analytic_index_space r → FiniteRelationWitnesses g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := analytic_index_space r), hK]
    exact factorial_growth_estimate_1 hR (by have := exists_common_period_mod_ideal.2; omega) (m1.trans exists_common_period_mod_ideal.1) (by simpa [two_mul] using dot_product_singleton_words.trans exists_common_period_mod_ideal.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) projection_relations_vanish mem_theta_addition_law_iff
      ((Finset.card_filter_le _ _).trans (h_ne_zero_969.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter laurent_series_compatible × (analytic_index_space r → FiniteRelationWitnesses g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (root_bound_of_power_product R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB h_ne_zero_969
  obtain ⟨x, S', t1, t2, matrix_submodule_bound_combined⟩ := exists_fiber_sum_ge_div (β := (Γ.filter laurent_series_compatible × (analytic_index_space r → FiniteRelationWitnesses g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ p) (D.θ q) ∧ arithmeticAction_1 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).Pol_101 ∧
      (witt_coordinate_lift_condition (arithmeticAction_1 x.1.1.1.1 q) ∧ period_matrix_bound_3 (1 / E 1 R) (arithmeticAction_1 x.1.1.1.1 q)) ∧ arithmeticAction_1 x.1.1.1.1 q ∈ arithmeticAction_1 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, SmallRangeSequence 𝔥 (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 x.1.1.1.1 q)) ∧ PolynomialExpressionBound 𝔥 ((1 + R) * N) ∧
        finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 x.1.1.1.1 q)) = x.2.1 ∧ matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔥 (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) T) → T ∈ D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h1 p hp
    have m := closed_subset hV a1
    choose o ho using (combine_algebra_blocks.off p m).2
    obtain ⟨def_100, -, -, _, -, par_102⟩ := s2 _ p (determinant_product_equations_of_fintype o p m ho)
    obtain ⟨-, n1, -, power_growth_estimate_of_le_pow⟩ := ((l.module_condition_1 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, power_growth_estimate_of_le_pow.ge ⟨_, (par_102.self_of_nhdsWithin m).1, rfl⟩, (par_102.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := exists_germ_transform G l weighted_product_pos_and_bound hR directional_data_of_sequence bracket_quadratic_form_le.1
    obtain ⟨γ', lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := hΓ γ g1
    have determinant_bounds_of_local_subgroups := matrix_action_mem_of_maps_le G l (germ_computable_of_mem l polynomial_bound_of_joint_filtration) bracket_quadratic_form_le.1
    have continuous_polynomial_of_lie_reduction : arithmeticAction_1 γ'.1 (arithmeticAction_1 (γ'⁻¹ * γ).1 q) = arithmeticAction_1 γ.1 q := by
      rw [← matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l polynomial_bound_of_joint_filtration) level_subgroup_of_matrix_and_polynomial bracket_quadratic_form_le.1, mul_inv_cancel_left]
    have matrix_bound_of_auxiliary_estimates := (D.sep p m _ determinant_bounds_of_local_subgroups).2 ⟨_, polynomial_bound_of_joint_filtration, q, bracket_quadratic_form_le, rfl⟩
    have local_valuation_bound_holds_2 := int_109 ⟨γ', Finset.mem_filter.2 ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩⟩ o _ polynomial_bound_of_joint_filtration q ⟨def_100 bracket_quadratic_form_le, definable_formula_exists_arrays⟩
    rw [mul_inv_cancel_left] at local_valuation_bound_holds_2
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 γ.1 q) = arithmeticAction_1 γ.1 '' D.map_aeval_eq_zero_of_ker_le p := by
      rw [((tendsto_diagonal_of_uniform r 𝔲 D V hV q bracket_quadratic_form_le.1).2 γ g1).2.1, ((tendsto_diagonal_of_uniform r 𝔲 D V hV p m).1 q bracket_quadratic_form_le.1 ((D.sep p m q bracket_quadratic_form_le.1).2 (mem_orbit_closure_of_mem _ bracket_quadratic_form_le))).1]
    obtain ⟨h_arg_3013, d1, d2⟩ := weighted_projectors_mul_inverse 𝔥 _ N a3 le_one_sub_inv_mul
    obtain ⟨δ, d3, -, analytic_complexity_bound⟩ := (l.analytic_continuity_1 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨h_arg_9682, valuation_bound_of_zero_free_polydisc⟩ := exists_rational_local_matrix_data G δ h_arg_3013
    have derivation_six_eq_zero := (d2 s hs' q bracket_quadratic_form_le.1).2 ⟨p, ((l.analytic_continuity_2 g r _ p n1).2.1 q bracket_quadratic_form_le).2.1.ge (mem_analytic_sequence_of_transform _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩⟩, o), ⟨_, (hB (exists_uniform_bound_of_small_sq_integral h_arg_9682) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 γ.1 q))).1⟩,
      ⟨_, (hB (exists_uniform_bound_of_small_sq_integral h_arg_9682) (polynomial_sum_bound (arithmeticAction_1 γ₁.1 s) (arithmeticAction_1 γ.1 q))).2⟩), _, determinant_bounds_of_local_subgroups, matrix_bound_of_auxiliary_estimates, ?_⟩
    rw [continuous_polynomial_of_lie_reduction, e1]
    refine ⟨local_valuation_bound_holds_2.1, g2, ⟨⟨_, mem_of_closed_of_elimination hV a1 determinant_bounds_of_local_subgroups matrix_bound_of_auxiliary_estimates, continuous_polynomial_of_lie_reduction⟩, local_valuation_bound_holds_2.2⟩, (closed_of_laurent_compatible G b hg D g1 cl).2.2.trans a2, h_arg_9682,
      analytic_complexity_bound s hs' q bracket_quadratic_form_le.1 ▸ ((transfer_lie_bounds G l d3 valuation_bound_of_zero_free_polydisc).2.2 _ derivation_six_eq_zero.1).2.1 derivation_six_eq_zero, homogeneous_bound_prod_pow ((transfer_lie_bounds G l d3 valuation_bound_of_zero_free_polydisc).1 _ d1) (lev_100 exists_symplectic_action_with_shift), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := matrix_action_mem_of_maps_le G l (admissible_inv l g1) hT
    have f2 := inverse_action_action G l (admissible_inv l g1) hT
    rw [inv_inv] at f2
    have map_ring_bifiltration_exp_mul_exp := ((transfer_lie_bounds G l (admissible_inv l d3) (rational_and_local_matrix_data_symm δ valuation_bound_of_zero_free_polydisc)).2.2 _ h.1).2.1 h
    rw [← f2, ← analytic_complexity_bound s hs' _ f1, inverse_action_action G l d3 (((l.analytic_continuity_1 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at map_ring_bifiltration_exp_mul_exp
    obtain ⟨T', lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := (d2 s hs' _ f1).1 map_ring_bifiltration_exp_mul_exp
    exact ⟨_, mem_of_closed_of_elimination cl (iterate_two_pow_le_ack T' lie_bracket_matrix_intertwine.1 bracket_eq_zero_of_fixed) f1 (polarization_symm ((D.sep _ f1 _ lie_bracket_matrix_intertwine.1).2 (mem_orbit_closure_of_mem _ lie_bracket_matrix_intertwine))), f2⟩) h3
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data using t2
  obtain ⟨β, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := valuation_growth_matrix_bound G l X lv.1 hd D f2 cut (h_loc_9411 x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((unit_equation_ratio_height_le _ _ i).trans (by rw [map_zeta_ratio_inv_action, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := parametric_polynomial_of_valuation_growth G l cn height_succ_le_pow_two exists_common_period_mod_ideal (ha r 𝔲 D) map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (dyadic_arithmetic_bound R m exists_symplectic_action_with_shift)) (S := S'.image fun p => arithmeticAction_1 x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 definable_exists_finite_coefficient_data) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := definable_formula_exists_arrays p hp
        obtain ⟨a', a2, a3⟩ := polarization_symm (definable_formula_exists_arrays p' hp')
        rw [← inverse_action_action G l (h_loc_9411 x.1.1) (bracket_quadratic_form_le p' hp'), ← show _ = arithmeticAction_1 _ (q p') from e, inverse_action_action G l (h_loc_9411 x.1.1) (bracket_quadratic_form_le p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((tendsto_diagonal_of_uniform r 𝔲 D V hV p (closed_subset hV (h1 p (t1 hp)).1)).1 _ (bracket_quadratic_form_le p hp) (definable_formula_exists_arrays p hp)).2 (((tendsto_diagonal_of_uniform r 𝔲 D V hV _ (bracket_quadratic_form_le p hp)).2
    _ (h_loc_9411 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (closed_of_laurent_compatible G b hg D (h_loc_9411 x.1.1) hV).1 mem_subfield_of_algebraic_sequence (e ▸ eva_104 p hp) triple_sub_one_mul_eq_zero u4 h_loc_20248))⟩

end is_admissible_matrix.MultivariatePolynomialRelations

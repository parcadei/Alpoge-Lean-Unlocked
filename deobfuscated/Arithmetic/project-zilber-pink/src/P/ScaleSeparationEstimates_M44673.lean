import P.IsIntegralOfPrimeLocalTests_M90633
import P.QuadraticFormLeOfWronskianBound_M63864
import P.ReindexSigmaOfAdmissible_M07028
import P.ExistsRightInverseMinorBound_M72383

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.ideal_tuple_condition
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
open PolynomialMatrix_4 (E Le)
open differentiable_function_integral_estimate.S (ad exists_bounded_conjugate_cocharacter chart_linear_comp_eq_transition exists_uniform_valuation_bound_of_is_algebraic)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

theorem scale_separation_estimates_1 {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .measure_singleton_eq_zero
  have n1 : Le 0 Q 1 := .exists_exponential_counting_parameters
  have power_growth_estimate_of_le_pow : Le 0 Q 2 := .exists_exponential_counting_parameters
  have eight_mul_sq_le_add_three_cube : Le 0 Q 4 := .exists_exponential_counting_parameters
  have complex_of_rooted_direction_system : Le 2 Q x := (ad (exists_bounded_conjugate_cocharacter (A hr) (A hr)) n1).hei_100 hx
  have cg : Le 9 Q z := ((exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (A hi).norm_group_error_le (chart_linear_comp_eq_transition (exists_bounded_conjugate_cocharacter eight_mul_sq_le_add_three_cube (A hM)) (exists_bounded_conjugate_cocharacter complex_of_rooted_direction_system (A hi)))) (chart_linear_comp_eq_transition (chart_linear_comp_eq_transition (A hM) (A h1)) (A h1))).hei_100 hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (exists_bounded_conjugate_cocharacter (ad power_growth_estimate_of_le_pow (A he)) (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter c2 c2) (exists_bounded_conjugate_cocharacter c2 c2))) (exists_bounded_conjugate_cocharacter (ad (exists_bounded_conjugate_cocharacter power_growth_estimate_of_le_pow (A hc)) power_growth_estimate_of_le_pow) (exists_bounded_conjugate_cocharacter (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((exists_uniform_valuation_bound_of_is_algebraic _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (PolynomialMatrix_4.valuation_comparison_of_relations hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((exists_bounded_conjugate_cocharacter (ad ((exists_bounded_conjugate_cocharacter (A le_rfl) (A le_rfl)).hei_100 hw) n1)
    (exists_bounded_conjugate_cocharacter (A hK) (exists_bounded_conjugate_cocharacter (chart_linear_comp_eq_transition (A hi) complex_of_rooted_direction_system) cg))).mono (by norm_num)))⟩
  ring

theorem finite_bound_of_embedding_weights (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exi_119 : relation_witness_polynomial_condition) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_congruent_lift_of_small_coordinates : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (ms : is_admissible_matrix.quartic_theta_matrix_submodule_condition)
    (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) : finset_condition_2 := by
  intro F S base_bound_of_witness cn g M lv ⟨r, 𝔲, D, B⟩ f R exists_common_period_mod_ideal
  have transfer_invariant_valuation_predicate := base_bound_of_witness.transfer_invariant_valuation_predicate.1
  have height_succ_le_pow_two : differentiable_function_integral_estimate.Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have lt := lt_growth_function transfer_invariant_valuation_predicate R
  have ft' := representation_bound_mono_1 exists_common_period_mod_ideal lt.le
  replace cn : uniformized_torsion_subgroup (exists_generators_with_coordinate_ratios (is_admissible_matrix.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M height_succ_le_pow_two _ f _ ft'
  obtain ⟨⟨exists_common_period_mod_ideal, f1, f2, -⟩, s1, -, mul_vec_eq_zero_of_det_ne_zero, -⟩ := exists_common_period_mod_ideal
  dsimp only at exists_common_period_mod_ideal f1 f2 s1 mul_vec_eq_zero_of_det_ne_zero
  have hg := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).good
  obtain ⟨m1, dot_product_singleton_words⟩ := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).pure.1.1.le
  have hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := s1.1
  have local_pair_relation : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans exists_common_period_mod_ideal.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans exists_common_period_mod_ideal.2
  have h3 : 3 ∣ M := lv.dvd_of_eval_norm_le three_pos (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := differentiable_function_integral_estimate.S.finset_polynomial_condition_of_submodule weighted_product_pos_and_bound ms g M height_succ_le_pow_two r R exists_common_period_mod_ideal
  obtain ⟨G, g2, hG⟩ := factorial_cardinality_bound (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, is_admissible_matrix.laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, derivation_order_submodule (F R) (aeval_preserves_congruence γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := is_admissible_matrix.period_coordinate_list.hypersurface_polynomial_bound a.G.f.matrix_nondegenerate a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition weighted_product_pos_and_bound m.1
    let ⟨δ, u', v'⟩ := (base_bound_of_witness.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := iterate_le_iterate_of_le_1 (m := 0) transfer_invariant_valuation_predicate (by norm_num) R
  have bracket_quadratic_form_le : F R ≤ F^[3] R := iterate_le_iterate_of_le_1 (m := 1) transfer_invariant_valuation_predicate (by norm_num) R
  have definable_formula_exists_arrays : F (F R) ≤ F^[3] R := iterate_le_iterate_of_le_1 (m := 2) transfer_invariant_valuation_predicate (by norm_num) R
  have eva_104 : F (E 9 (F R)) ≤ F^[3] R := map_le_succ_iterate transfer_invariant_valuation_predicate (special_linear_of_iterate (m := 1) transfer_invariant_valuation_predicate (hR.mono lt.le) le_rfl)
  have definable_exists_finite_coefficient_data : ∀ k ≤ 999, E k R ≤ F R := fun k l => special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate hR le_rfl l
  have up : E 1 (F^[3] R) ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := (special_linear_of_iterate transfer_invariant_valuation_predicate (hR.mono q0) le_rfl).trans (iterate_le_iterate_of_le_1 (n := 99) transfer_invariant_valuation_predicate (by norm_num) R)
  have h_le_1938 := (base_bound_of_witness.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans exists_common_period_mod_ideal.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, matrix_submodule_bound_combined⟩ := is_admissible_matrix.period_coordinate_list.bounded_coefficients_det_transform a.G a.l D hR g1 r1
    have c := ((definable_exists_finite_coefficient_data 9 (by norm_num)).trans bracket_quadratic_form_le).trans ((PolynomialMatrix_4.le_expansion 1 _).trans up)
    have frame_residual : B.D.y₀ ∈ B.D.X := N.AnalyticPolynomialMaps.frame_residual
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, ArithmeticMatrix.L.image_mem_iff_of_transform ⟨t1.1, frame_residual⟩, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩, ⟨is_admissible_matrix.homogeneous_bound_prod_pow t2 c, 1,
      le_trans (by omega) ((PolynomialMatrix_4.le_expansion 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := matrix_submodule_bound_combined.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, ArithmeticMatrix.L.image_mem_iff_of_transform ⟨v.1, m.2⟩, L.mem_derivation_residue_set_top⟩, Prod.ext w (arithmetic_action_one_2 _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l (is_admissible_matrix.germ_computable_of_mem a.l u) w.1.1, RationalBoxApproximation.matrix_action_mem_of_maps_le x₀.lv v (ArithmeticMatrix.L.mem_of_image_kernel w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, h_arg_9084⟩ := integral_coordinate_specialization (b := F R) x₀ ms (fun y q => polynomial_bound_of_arithmetic_valuation a weighted_product_pos_and_bound arithmetic_valuation_condition_holds g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (base_bound_of_witness.red _ _ (height_growth_bounds_mono_1 mul_vec_eq_zero_of_det_ne_zero (lt.le.trans (PolynomialMatrix_4.le_expansion 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => scale_separation_estimates_1 (i := Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)) (x := Fintype.card (is_admissible_matrix.analytic_index_space r)) (hR.mono q0)
    (exists_common_period_mod_ideal.2.trans q0) (s1.2.1.1.trans q0) (mul_vec_eq_zero_of_det_ne_zero.2.1.1.trans q0) ((m1.trans exists_common_period_mod_ideal.1).trans q0)
    (le_trans (by simpa [two_mul] using dot_product_singleton_words.trans exists_common_period_mod_ideal.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (definable_exists_finite_coefficient_data 29 (by norm_num))).trans bracket_quadratic_form_le) eva_104 definable_formula_exists_arrays (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(bounded_family_card_le a x₀ hg hb height_bound_of_valuation_bounds l1 red hG h_arg_9084).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have sum_mul_map_sub_sum := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, projection_eq_of_bracket_eq_zero⟩, -⟩, transpose_mul_form_eq_form_mul⟩ := differentiable_function_integral_estimate.S.projective_image_of_spec fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (bounded_family_coordinate_estimate a x₀ hg hb height_bound_of_valuation_bounds l1 red hG h_arg_9084 exi_119 cn D (fun i => (f2 i).trans_lt lt) (by omega) sum_mul_map_sub_sum.1 h2) c
  rw [Fintype.card_fun (α := is_admissible_matrix.analytic_index_space r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((PolynomialMatrix_4.finite_family_element.independent_germ_family_bound fx f.model sum_mul_map_sub_sum).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (h_le_1938.trans bracket_quadratic_form_le)))).2.trans up), projection_eq_of_bracket_eq_zero⟩, fun _ => trivial⟩, transpose_mul_form_eq_form_mul⟩
end ArithmeticAlgebra.ideal_tuple_condition

module
public import P.ProjectiveImageCriterion_M90199
public import P.Jump_M35996

@[expose] public section

namespace w_arith.number_field_absolute_value_condition_33
open w_arith.V.EffectiveForm_1

def field_growth_bound : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem prime_power_window_bound_1 : Num_100 field_growth_bound :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem computable_prime_power_bound : Computable field_growth_bound := by
  have ten_101 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have log_height_add_le_of_finrank_le : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (ten_101.comp log_height_add_le_of_finrank_le log_height_add_le_of_finrank_le).to_comp

theorem computable_height_bound_of_bombieri_lang (h : bombieri_lang_height_conjecture) : Computable projective_image_extension_degree_bound := by
  have hi : ∀ i, Computable (jump_1^[i] field_growth_bound) := fun i => by
    induction i with
    | zero => exact computable_prime_power_bound
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem height_bound_eq_iterated_jump : projective_image_extension_degree_bound = jump_1 (jump_1 (jump_1^[4] field_growth_bound)) := by
  change jump_1^[4 + 1 + 1] field_growth_bound = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem iterate_ack_le_succ (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem eight_mul_pow_le_ack_add {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem jump_le_iterate_ack {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump_1 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_le_succ m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := eight_mul_pow_le_ack_add (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := eight_mul_pow_le_ack_add (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_jump_le_ack {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump_1^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact jump_le_iterate_ack (by omega) ih b

theorem ack_three_add_three (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem field_bound_le_ack_iterate (b : ℕ) : field_growth_bound b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : field_growth_bound b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [ack_three_add_three, ack_three_add_three]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := iterate_ack_le_succ 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := ack_three_add_three b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem height_bound_le_ackermann (g : ℕ) : projective_image_extension_degree_bound g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (iterate_jump_le_ack field_bound_le_ack_iterate 6 g).trans (iterate_ack_le_succ 10 5 g)

theorem valuation_criterion_of_polynomial_bounds_1 (polynomial_transformation_condition_holds : polynomial_coefficient_hypothesis) (exists_bounded_polynomial_division : polynomial_identity_condition_11) (exists_degree_bounded_matrix_reduction : bounded_polynomial_matrix_row_reduction)
    (polynomial_relation_estimate : block_polynomial_condition_1) (graded_polynomial_bound : polynomial_elimination_property_5) (polynomial_support_condition_holds_3 : polynomial_support_condition_20)
    (field_property_2 : polynomial_family_condition_25) (field_polynomial_criterion_3 : polynomial_evaluation_condition_56) (field_statement_holds : polynomial_relation_condition_44)
    (polynomial_relation_of_interpolation : elimination_of_lifted_substitution) (specialization_condition_of_lift : polynomial_specialization_condition_83) (valuation_mvpoly_data : resultant_specialization_bound) (multivariate_relation_condition_holds_1 : multivariate_relation_condition_19)
    (polynomial_elimination_condition_holds : polynomial_relation_principle) (polynomial_statement_holds : polynomial_descent_condition_3) (linear_independence_at_prime_2 : affine_ratio_cover_of_prime_independence)
    (defined_over_subfield_1 : is_defined_over_subfield) (interfield_integrality_1 : rank_one_root_relations_of_jet_growth) (intermediate_field_integrality_holds_2 : point_coordinates_of_common_modulus_lift)
    (integral_descent_condition_holds : integral_descent_condition_4) (integral_growth_transfer_holds : integral_growth_transfer) (integral_extension_statement_holds : lift_integrality_of_rank_one_root_relations)
    (integral_extension_condition_holds_5 : lift_integrality_of_polynomial_system) (integral_extension_condition_of_lift : lift_field_comparison_of_equivariant_family) (multivariate_polynomial_statement_holds : denominator_submodule_mem_criterion)
    (integral_polynomial_statement_holds : exists_finite_overalgebra_with_integrality_test) (exists_bounded_submodule_chain_step : integral_field_extension_condition_1) (integral_field_extension_bound : lift_integrality_of_modulus_approximation)
    (exists_compatible_extensions_to_alg_closure : field_extension_type_of_theta_locus) (integral_extension_of_theta_locus : integral_extension_of_theta_locus_1) (intermediate_field_integrality_holds_4 : intermediate_field_lifting_of_adapted_family)
    (integral_lifting_condition_holds : integral_lifting_condition_1) (size : ∀ G G', theta_locus_at 3 G G' → Pol_100.EquivariantRadialContraction G')
    (integral_size_bound_1 : Pol_100.integral_extension_transfer_at_theta_locus) (effective_form_bombieri_lang_height : bombieri_lang_height_conjecture) : GrowthDualityHypotheses := by
  have h_loc_15543 : polynomial_matrix_bound_of_total_degree := graded_polynomial_bound (polynomial_relation_estimate polynomial_transformation_condition_holds exists_bounded_polynomial_division exists_degree_bounded_matrix_reduction)
  have h₀ : Num_100 field_growth_bound := prime_power_window_bound_1
  have key : ∀ S, Num_100 S → StableLiftFamily S CommonModulusApproximation_1 → StableLiftFamily S degree_bound_le_of_le_genus → StableLiftFamily S bounded_linear_noether_normalization_1 →
      StableLiftFamily (jump_1 (jump_1 S)) fun G => CommonModulusApproximation_1 G ∧ polynomial_jet_compatibility G ∧ ValuationRingParametrization G := by
    intro S hS sizes degrees h_loc_6606
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        StableLiftFamily (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.lift_iterate_of_prime_power_window i hG')
    have is_term_eval_section : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), StableLiftFamily (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.polynomial_cost_le_iterate hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), StableLiftFamily (S^[99 ^ j]) A → j ≤ i → StableLiftFamily (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.polynomial_cost_le_iterate hji b).trans (hG b)
    have h_loc_11686 : StableLiftFamily (S^[99 ^ 0]) CommonModulusApproximation_1 := fun G hG => sizes G fun b => by simpa using hG b
    have h_loc_16394 : StableLiftFamily (S^[99 ^ 0]) degree_bound_le_of_le_genus := fun G hG => degrees G fun b => by simpa using hG b
    have h_loc_20125 : StableLiftFamily (S^[99 ^ 0]) bounded_linear_noether_normalization_1 := fun G hG =>
      h_loc_6606 G fun b => by simpa using hG b
    have h_loc_8713 : StableLiftFamily (S^[99 ^ 1]) fun G => comm_ring_family_condition G fun Λ _ => IsField Λ :=
      step 0 fun G' h => field_property_2 h_loc_15543 _ G' h (is_term_eval_section 0 h_loc_16394 le_rfl)
    have solve : StableLiftFamily (S^[99 ^ 1]) polynomial_elimination_principle :=
      step 0 fun G' h => polynomial_relation_of_interpolation h_loc_15543 _ G' h (is_term_eval_section 0 h_loc_16394 le_rfl)
    have saturation : StableLiftFamily (S^[99 ^ 1]) exists_derivation_adjustment_for_square_bounds :=
      step 0 fun G' h => valuation_mvpoly_data h_loc_15543 _ G' h (is_term_eval_section 0 h_loc_16394 le_rfl)
    have h_loc_7214 : StableLiftFamily (S^[99 ^ 1]) bounded_regular_linear_combination_mod_ideal :=
      step 0 fun G' h => polynomial_statement_holds h_loc_15543 _ G' h (is_term_eval_section 0 h_loc_16394 le_rfl)
    have h_loc_14262 : StableLiftFamily (S^[99 ^ 1]) intermediate_field_lifting := step 0 fun G' h =>
      intermediate_field_integrality_holds_4 _ G' h (is_term_eval_section 0 h_loc_11686 le_rfl).1.2.1 (is_term_eval_section 0 h_loc_11686 le_rfl).1.2.2.2.1
    have h_loc_12702 : StableLiftFamily (S^[99 ^ 1]) integral_descent_condition := step 0 fun G' h => integral_lifting_condition_holds _ G' h
    have exponent_growth : StableLiftFamily (S^[99 ^ 2]) exponent_growth_condition := step 1 fun G' h =>
      defined_over_subfield_1 _ G' h (is_term_eval_section 1 h_loc_11686 (by norm_num)) (is_term_eval_section 1 h_loc_20125 (by norm_num))
        (is_term_eval_section 1 h_loc_14262 le_rfl) (is_term_eval_section 1 h_loc_12702 le_rfl)
    have exists_derivation_test_family : StableLiftFamily (S^[99 ^ 1]) affine_ratio_cover_point_coordinates :=
      step 0 fun G' h => intermediate_field_integrality_holds_2 _ G' h (is_term_eval_section 0 h_loc_11686 le_rfl)
    have torsion_free_over_simple_extension : StableLiftFamily (S^[99 ^ 2]) polynomial_relation_condition :=
      step 1 fun G' h => field_polynomial_criterion_3 _ G' h (is_term_eval_section 1 h_loc_8713 le_rfl)
    have common_zero_eq_zero : StableLiftFamily (S^[99 ^ 2]) affine_ratio_polynomial_system_condition := step 1 fun G' h => specialization_condition_of_lift _ G' h (is_term_eval_section 1 solve le_rfl)
    have syzygies : StableLiftFamily (S^[99 ^ 3]) polynomial_reduction_condition_1 :=
      step 2 fun G' h => field_statement_holds _ G' h (is_term_eval_section 2 h_loc_8713 (by norm_num)) (is_term_eval_section 2 torsion_free_over_simple_extension le_rfl)
    have h_loc_19946 : StableLiftFamily (S^[99 ^ 3]) irreducibility_under_root_specialization :=
      step 2 fun G' h => integral_extension_condition_holds_5 _ G' h (is_term_eval_section 2 common_zero_eq_zero le_rfl)
    have h_loc_20437 : StableLiftFamily (S^[99 ^ 4]) multivariate_polynomial_condition_6 :=
      step 3 fun G' h => multivariate_relation_condition_holds_1 _ G' h (is_term_eval_section 3 syzygies le_rfl)
    have regular : StableLiftFamily (S^[99 ^ 5]) Regular_1 :=
      step 4 fun G' h => polynomial_elimination_condition_holds _ G' h (is_term_eval_section 4 h_loc_20437 le_rfl) (is_term_eval_section 4 solve (by norm_num))
    have exists_curve_derivation_bound : StableLiftFamily (S^[99 ^ 5]) AffineRatioCover := step 4 fun G' h => linear_independence_at_prime_2 _ G' h (is_term_eval_section 4 h_loc_20437 le_rfl)
    have linear : StableLiftFamily (S^[99 ^ 5]) polynomial_jet_compatibility := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 torsion_free_over_simple_extension (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 common_zero_eq_zero (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 h_loc_20437 (by norm_num) G hG,
        regular G hG, up 5 h_loc_7214 (by norm_num) G hG, exists_curve_derivation_bound G hG⟩
    have relations : StableLiftFamily (S^[99 ^ 6]) RankOneRootRelations :=
      step 5 fun G' h => interfield_integrality_1 _ G' h (is_term_eval_section 5 linear le_rfl) (is_term_eval_section 5 exponent_growth (by norm_num))
    have exists_marked_curve_family : StableLiftFamily (S^[99 ^ 7]) EquivariantVectorCovectorFamily := step 6 fun G' h =>
      integral_descent_condition_holds _ G' h (is_term_eval_section 6 linear (by norm_num)) (is_term_eval_section 6 relations le_rfl) (is_term_eval_section 6 exists_derivation_test_family (by norm_num))
    have kernel : StableLiftFamily (S^[99 ^ 7]) integral_field_extension_condition_2 := step 6 fun G' h =>
      integral_growth_transfer_holds _ G' h (is_term_eval_section 6 linear (by norm_num)) (is_term_eval_section 6 relations le_rfl) (is_term_eval_section 6 exists_derivation_test_family (by norm_num))
    have h_loc_18846 : StableLiftFamily (S^[99 ^ 7]) smooth_at_level_of_formally_smooth := step 6 fun G' h =>
      integral_extension_statement_holds _ G' h (is_term_eval_section 6 linear (by norm_num)) (is_term_eval_section 6 relations le_rfl)
    have h_loc_18079 : StableLiftFamily (S^[99 ^ 8]) integral_field_comparison := step 7 fun G' h =>
      integral_extension_condition_of_lift _ G' h (is_term_eval_section 7 h_loc_11686 (by norm_num)) (is_term_eval_section 7 linear (by norm_num))
        (is_term_eval_section 7 exponent_growth (by norm_num)) (is_term_eval_section 7 relations (by norm_num)) (is_term_eval_section 7 exists_marked_curve_family le_rfl)
        (is_term_eval_section 7 h_loc_19946 (by norm_num))
    have h_loc_7878 : StableLiftFamily (S^[99 ^ 8]) intermediate_field_integrality := step 7 fun G' h =>
      integral_field_extension_bound multivariate_polynomial_statement_holds _ G' h (is_term_eval_section 7 h_loc_11686 (by norm_num)) (is_term_eval_section 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, StableLiftFamily (S^[99 ^ j]) A → j ≤ 99 → A (jump_1 S) :=
      fun h hj => h _ fun b => hS.iterate_pow_le_jump hj b
    have closure : StableLiftFamily (jump_1 (jump_1 S)) field_extension_type := fun G hG =>
      exists_compatible_extensions_to_alg_closure integral_polynomial_statement_holds exists_bounded_submodule_chain_step (jump_1 S) G ⟨hS.jump_1, hG⟩ (below h_loc_11686 (by norm_num))
        (below exponent_growth (by norm_num)) (below h_loc_7878 (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, StableLiftFamily (S^[99 ^ j]) A → j ≤ 99 → StableLiftFamily (jump_1 (jump_1 S)) A :=
      fun h hj G hG => h G fun b => ((hS.iterate_pow_le_jump hj b).trans (hS.jump_1.le_jump_of_two_iterate_bounds b)).trans (hG b)
    exact fun G hG => ⟨top h_loc_11686 (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top exists_marked_curve_family (by norm_num) G hG, top kernel (by norm_num) G hG,
        top h_loc_18846 (by norm_num) G hG, top h_loc_18079 (by norm_num) G hG, closure G hG⟩⟩
  have h_loc_15327 := size field_growth_bound (jump_1^[3] field_growth_bound) ⟨h₀, fun _ => le_rfl⟩
  have sizes : StableLiftFamily (jump_1^[4] field_growth_bound) CommonModulusApproximation_1 := fun G hG => by
    refine ⟨size field_growth_bound G ⟨h₀, fun b => (h₀.iterate_jump_le_add 3 1 b).trans (hG b)⟩,
      integral_size_bound_1 (jump_1^[3] field_growth_bound) G ⟨h₀.prime_power_window_iterate_jump_1 3, fun b => ?_⟩ h_loc_15327.1 h_loc_15327.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' jump_1 3 field_growth_bound]
    exact hG b
  have degrees : StableLiftFamily (jump_1^[4] field_growth_bound) degree_bound_le_of_le_genus := fun G hG =>
    polynomial_support_condition_holds_3 (jump_1^[3] field_growth_bound) G ⟨h₀.prime_power_window_iterate_jump_1 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump_1 3 field_growth_bound]
      exact hG b⟩
  have h_loc_6606 : StableLiftFamily (jump_1^[4] field_growth_bound) bounded_linear_noether_normalization_1 := fun G hG =>
    integral_extension_of_theta_locus (jump_1^[3] field_growth_bound) G ⟨h₀.prime_power_window_iterate_jump_1 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump_1 3 field_growth_bound]
      exact hG b⟩ h_loc_15327.1 h_loc_15327.2.2.2.1
  refine ⟨h_loc_15543, ?_, computable_height_bound_of_bombieri_lang effective_form_bombieri_lang_height, height_bound_le_ackermann, ?_⟩ <;> rw [height_bound_eq_iterated_jump]
  · exact (h₀.prime_power_window_iterate_jump_1 4).jump_1.jump_1
  · exact key _ (h₀.prime_power_window_iterate_jump_1 4) sizes degrees h_loc_6606

end w_arith.number_field_absolute_value_condition_33

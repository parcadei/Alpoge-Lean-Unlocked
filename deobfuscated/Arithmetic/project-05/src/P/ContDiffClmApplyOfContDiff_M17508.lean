module
public import P.DiagonalBound_M89310
public import P.BoundedProjectiveMap_M62262
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Module w_arith.V.EffectiveForm_1

def sequence_bound_condition (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (unimodular_lift_bound_2 G j)

variable {G : ℕ → ℕ}

theorem lift_of_lt_prime_power_window (hG : Num_100 G) {i j : ℕ} (hij : i < j) :
    Lift (unimodular_lift_bound_2 G i) (unimodular_lift_bound_2 G j) :=
  hG.lift_iterate_of_prime_power_window i (hG.polynomial_cost_le_iterate hij)

theorem le_unimodular_lift_bound (hG : Num_100 G) (j b : ℕ) : G b ≤ unimodular_lift_bound_2 G j b :=
  hG.polynomial_cost_le_iterate (Nat.zero_le j) b

theorem sequence_bound_condition.con_101 (hG : Num_100 G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (unimodular_lift_bound_2 G k) G' → P G') : sequence_bound_condition G (k + 1) P :=
  fun _ hj => h _ (lift_of_lt_prime_power_window hG hj)

theorem sequence_bound_of_arithmetic_bound (h₁ : number_field_polynomial_bound_condition) (h₂ : number_field_degree_condition_2) (h₃ : number_field_coefficient_condition_4)
    (h₄ : number_field_polynomial_condition_15) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : polynomial_bound_spec_4 C) :
    sequence_bound_condition (specialize_arithmetic_bound C) 4 uniform_solution_bound := by
  have hG := specialized_bound_prime_power_window C
  have a₀ := integer_bound_of_specialize_le hC (le_unimodular_lift_bound hG 0)
  have a₁ := h₁ _ _ (lift_of_lt_prime_power_window hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (lift_of_lt_prime_power_window hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (lift_of_lt_prime_power_window hG (by norm_num : 2 < 3)) a₂
  exact sequence_bound_condition.con_101 hG 3 fun _ h => h₄ _ _ h a₃

theorem diagonal_bounds_of_integer_estimate (h₁ : number_field_polynomial_bound_condition) (h₂ : number_field_degree_condition_2) (h₃ : number_field_coefficient_condition_4)
    (h₄ : number_field_polynomial_condition_15) (h₅ : number_field_polynomial_bound_40) (h₆ : number_field_polynomial_estimate_46)
    (h₇ : number_field_polynomial_criterion_21) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : polynomial_bound_spec_4 C) :
    (field_polynomial_bound_condition_2 (diagonal_bound_1 C) ∧ uniform_integer_condition (diagonal_bound_1 C 2)) ∧
      diagonal_bound_condition (diagonal_bound_1 C) ∧
        auxiliary_polynomial_bound_condition (diagonal_bound_1 C) ∧ fixed_number_field_bound (diagonal_bound_1 C 3) :=
  have h := sequence_bound_of_arithmetic_bound h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (lift_of_lt_prime_power_window (specialized_bound_prime_power_window C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def polynomial_arithmetic_growth_conditions (G : ℕ → ℕ) : Prop :=
  prime_weight_growth_condition G ∧ bounded_polynomial_bezout_coefficients G ∧ local_degree_growth_condition G ∧ is_dedekind_bound G ∧ uniform_scaled_minpoly_condition G ∧
    bounded_separable_integer_multiple G ∧ uniform_bounded_height_cardinality_bound G ∧ prime_growth_condition G

theorem number_field_bound_of_dedekind_lift (h_arg_13055 : dedekind_uniformity) (h_arg_6077 : exists_mul_vec_solution_height_bound)
    (h_arg_5417 : uniform_local_condition)
    (h_arg_4414 : dedekind_sequence_condition) (h_arg_8763 : dedekind_uniformity_condition_4)
    (h_arg_12198 : dedekind_finiteness_condition_1)
    (h_arg_2374 : uniform_field_bound_of_lift) (h_arg_9314 : dedekind_lift_condition)
    (h_arg_2704 : has_continuous_derivative)
    (h_arg_9116 : number_field_orbit_condition) (hG : Num_100 G) : sequence_bound_condition G 2 polynomial_arithmetic_growth_conditions := by
  have l := lift_of_lt_prime_power_window hG (by norm_num : 0 < 1)
  refine sequence_bound_condition.con_101 hG 1 fun G' h => ?_
  have hc := h_arg_8763 _ _ h (h_arg_4414 _ _ l h_arg_6077)
  exact ⟨h_arg_4414 _ _ h h_arg_6077, hc.1, hc.2, h_arg_12198 _ _ h h_arg_13055
    h_arg_5417, h_arg_2374 _ _ h, h_arg_9314 _ _ h h_arg_13055
      (h_arg_2374 _ _ l),
    h_arg_2704 _ _ h (h_arg_2374 _ _ l), h_arg_9116 _ _ h⟩

theorem sequence_bound_of_unimodular_lift (h_arg_12449 : uniform_global_condition) (h_arg_13055 : dedekind_uniformity)
    (h_arg_9066 : field_bound_of_lift_and_solution_bound)
    (hG : Num_100 G) (hT : sequence_bound_condition G 2 polynomial_arithmetic_growth_conditions) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : field_solution_bound F (unimodular_lift_bound_2 G 2) g) :
    sequence_bound_condition G 3 fun G' => field_bound_from F G' g :=
  have h := hT 2 le_rfl
  sequence_bound_condition.con_101 hG 2 fun _ l => h_arg_9066 _ _ l h_arg_12449 h_arg_13055 h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def number_field_sequence_condition_1 (G : ℕ → ℕ) : Prop := field_growth_bound_1 G ∧ integral_growth_bound G ∧ dedekind_growth_bound_spec G

theorem number_field_bound_of_ideal_conditions (h_arg_2635 : valuation_condition_on_number_fields_2) (h_arg_9919 : number_field_uniformity_hypothesis)
    (h_arg_9116 : number_field_orbit_condition)
    (h_arg_8543 : index_condition_of_homogeneous_specialization) (h_arg_12610 : dedekind_degree_condition_2) (h_arg_4762 : dedekind_integrality_condition_7)
    (h_arg_14652 : dedekind_ideal_condition_32)
    (h_arg_4472 : binary_auxiliary_specialization_ne_zero) (h_arg_9942 : dedekind_field_condition_27) (h_arg_673 : dedekind_norm_condition_5)
    (h_arg_2142 : dedekind_prime_condition_18)
    (hG : Num_100 G) (hT : sequence_bound_condition (jump_1 (jump_1 G)) 2 polynomial_arithmetic_growth_conditions) :
    sequence_bound_condition (jump_1 (jump_1 G)) 5 number_field_sequence_condition_1 := by
  have blo_104 := hG.jump_1.jump_1
  have hc : prime_growth_condition (jump_1 G) := h_arg_9116 G _ (theta_locus_at.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := h_arg_9942 (jump_1 G) _ ⟨hG.jump_1, le_unimodular_lift_bound blo_104 4⟩ h_arg_8543 hc
  have a₃ := h_arg_12610 _ _ (lift_of_lt_prime_power_window blo_104 (by norm_num : 2 < 3)) h_arg_8543
    (hT 2 le_rfl).1
  have a₄ := h_arg_4762 _ _ (lift_of_lt_prime_power_window blo_104 (by norm_num : 3 < 4)) h_arg_9919 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact sequence_bound_condition.con_101 blo_104 4 fun _ l =>
    ⟨h_arg_14652 _ _ l a₄ hp, h_arg_673 _ _ l h_arg_2635 h_arg_4472 hi hd hb hq,
      h_arg_2142 _ _ l h_arg_2635 h_arg_4472 hi hd hb hq⟩

theorem arithmetic_bound_of_polynomial_conditions_1 (h_arg_12449 : uniform_global_condition) (h_arg_13055 : dedekind_uniformity)
    (h_arg_9066 : field_bound_of_lift_and_solution_bound)
    (h_arg_3037 : number_field_reduction_condition_3) (h_arg_4091 : exists_bounded_iterate_high_degree_polynomial)
    (h_arg_7581 : exists_bounded_iterate_algebraic_set)
    (h_arg_12614 : iterate_polynomial_coprime_factorization) (h_arg_4974 : dedekind_factorization_condition_4)
    (h_arg_4812 : dedekind_class_condition)
    (h_arg_6891 : dedekind_extension_condition_49) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : sequence_bound_condition (jump_1 (jump_1 (specialize_arithmetic_bound A))) 2 polynomial_arithmetic_growth_conditions)
    (hO : sequence_bound_condition (jump_1 (jump_1 (specialize_arithmetic_bound A))) 5 number_field_sequence_condition_1)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : field_solution_bound F (unimodular_lift_bound_2 (jump_1 (jump_1 (specialize_arithmetic_bound A))) 2) g) :
    number_field_parameter_condition_3 F g (specialized_growth_bound A g) ∧ eventual_projective_orbit_place_condition F g (specialized_growth_bound A g) := by
  have blo_104 := (specialized_bound_prime_power_window A).jump_1.jump_1
  have hr := h_arg_4974 _ _ (lift_of_lt_prime_power_window blo_104 (by norm_num : 3 < 5)) h_arg_12449 F g
    (sequence_bound_of_unimodular_lift h_arg_12449 h_arg_13055 h_arg_9066 blo_104 hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := lift_of_lt_prime_power_window blo_104 (by norm_num : 5 < 9)
  exact ⟨h_arg_4812 _ _ l h_arg_13055 h_arg_3037 h_arg_4091 he hl g F hF hr,
    h_arg_6891 _ _ l h_arg_13055 h_arg_3037 h_arg_7581 h_arg_12614 he
      hl ho g F hF hr⟩

theorem lift_bound_le_double_jump (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    specialize_arithmetic_bound A b ≤ unimodular_lift_bound_2 (jump_1 (jump_1 (specialize_arithmetic_bound A))) j b :=
  have hG := specialized_bound_prime_power_window A
  ((hG.le_jump_of_two_iterate_bounds b).trans (hG.jump_1.le_jump_of_two_iterate_bounds b)).trans (le_unimodular_lift_bound hG.jump_1.jump_1 j b)

theorem unimodular_bound_of_prime_power_window (h_arg_13520 : arithmetic_place_condition_1) (h_arg_13055 : dedekind_uniformity)
    (h_arg_12737 : uniform_polynomial_bound_of_growth)
    (h_arg_14281 : number_field_ideal_condition_12) (h_arg_11694 : dedekind_growth_of_lift_1)
    (h_arg_8959 : field_height_condition)
    (h_arg_2254 : field_degree_condition_4) (hG : Num_100 G) (hR : extension_growth_bound_2 (unimodular_lift_bound_2 G 0)) :
    sequence_bound_condition G 4 fun G' => complex_set_line_count_condition G' ∧ complex_circle_counting_spec G' := by
  have a₁ := h_arg_12737 _ _ (lift_of_lt_prime_power_window hG (by norm_num : 0 < 1)) h_arg_13055
    h_arg_13520 hR
  have a₂ := h_arg_14281 _ _ (lift_of_lt_prime_power_window hG (by norm_num : 1 < 2)) a₁
  have l := lift_of_lt_prime_power_window hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨h_arg_8959 _ _ (lift_of_lt_prime_power_window hG (by omega)) a₂,
    h_arg_2254 _ _ (lift_of_lt_prime_power_window hG hj) (h_arg_11694 _ _ l)
      (h_arg_8959 _ _ l a₂)⟩

theorem number_field_bound_of_multivariate_data (h_arg_12449 : uniform_global_condition)
    (h_arg_13520 : arithmetic_place_condition_1)
    (h_arg_13055 : dedekind_uniformity) (h_arg_2635 : valuation_condition_on_number_fields_2) (h_arg_6077 : exists_mul_vec_solution_height_bound)
    (h_arg_5417 : uniform_local_condition)
    (h_arg_9919 : number_field_uniformity_hypothesis) (h_arg_9066 : field_bound_of_lift_and_solution_bound) (h_arg_6036 : dedekind_family_condition)
    (h_arg_8666 : log_abs_le_height_of_primitive_tuple)
    (h_arg_9549 : field_discriminant_condition_1) (h_arg_13725 : field_ideal_condition_3)
    (h_arg_3156 : dedekind_bound_condition_5)
    (h_arg_13747 : field_norm_condition) (h_arg_14685 : dedekind_growth_of_lift_and_prime_weight)
    (h_arg_12320 : field_prime_condition)
    (h_arg_14767 : field_ramification_condition) (h_arg_5558 : field_extension_condition_23)
    (h_arg_11825 : fractional_linear_conjugate_zeros_in_lattice)
    (h_arg_12146 : field_integrality_condition_1) (h_arg_9399 : field_uniformity_condition)
    (hG : Num_100 G)
    (hT : sequence_bound_condition G 2 polynomial_arithmetic_growth_conditions)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], genus_field_condition g F →
      field_solution_bound F (unimodular_lift_bound_2 G 2) g) : sequence_bound_condition G 8 uniform_arithmetic_growth := by
  have l₃ := lift_of_lt_prime_power_window hG (by norm_num : 3 < 4)
  have l₄ := lift_of_lt_prime_power_window hG (by norm_num : 4 < 5)
  have l₅ := lift_of_lt_prime_power_window hG (by norm_num : 5 < 6)
  have a₄ : field_sequence_bound (unimodular_lift_bound_2 G 4) := fun g F _ _ hF =>
    h_arg_6036 _ _ l₃ h_arg_5417 F g
      (sequence_bound_of_unimodular_lift h_arg_12449 h_arg_13055 h_arg_9066 hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := h_arg_3156 _ _ l₄ a₄ (h_arg_9549 _ _ l₃ h_arg_2635)
    (h_arg_13725 _ _ l₃ h_arg_8666 h_arg_9919)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := h_arg_12320 _ _ l₅ h_arg_13055 (h_arg_13747 _ _ l₄ h_arg_6077) a₅
    (h_arg_14685 _ _ l₄ h_arg_9919 (hT 4 (by norm_num)).1) hd hq
  have a₇ := h_arg_12146 _ _ (lift_of_lt_prime_power_window hG (by norm_num : 6 < 7))
    (h_arg_5558 h_arg_13520) h_arg_11825
      (h_arg_14767 _ _ l₅ h_arg_13520) a₆
  exact sequence_bound_condition.con_101 hG 7 fun _ l => h_arg_9399 _ _ l a₇

theorem dedekind_bound_of_prime_power_window (h_arg_11694 : dedekind_growth_of_lift_1)
    (h_arg_852 : field_local_condition)
    (h_arg_13306 : field_global_condition) (h_arg_14547 : field_finiteness_condition)
    (h_arg_13780 : number_field_ideal_condition_9)
    (h_arg_6191 : field_effectivity_condition) (hG : Num_100 G)
    (hF : sequence_bound_condition G 4 fun G' => complex_set_line_count_condition G' ∧ complex_circle_counting_spec G')
    (hC : sequence_bound_condition G 8 uniform_arithmetic_growth) :
    uniform_coefficient_bound_1 (unimodular_lift_bound_2 G 12) ∧ polynomial_bound_condition_5 (unimodular_lift_bound_2 G 12) ∧
      diagonal_growth_bound_condition (unimodular_lift_bound_2 G 12) ∧ polynomial_height_bound_condition_2 (unimodular_lift_bound_2 G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : sequence_bound_condition G 9 uniform_coefficient_bound_1 := sequence_bound_condition.con_101 hG 8 fun _ l =>
    (h_arg_13306 _).2
    (h_arg_852 _ _ l (h_arg_11694 _ _ (lift_of_lt_prime_power_window hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : sequence_bound_condition G 10 polynomial_bound_condition_5 :=
    sequence_bound_condition.con_101 hG 9 fun _ l => h_arg_14547 _ _ l (a₉ 9 le_rfl)
  have l := lift_of_lt_prime_power_window hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), h_arg_13780 _ _ l (a₁₀ 10 le_rfl),
    h_arg_6191 _ _ l (a₁₀ 10 le_rfl)⟩

end Corollaries_1.NumberFieldPolynomials_4

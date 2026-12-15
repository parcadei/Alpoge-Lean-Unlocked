import P.BinaryPolynomialBound_M45735
import P.ArithmeticCondition_M77165

namespace w_arith.exists_symplectic_action_with_shift.finite_set_log_bound
open AbcStatement_1 w_arith.E.finite_set_log_bound w_arith.E.ValuationOperatorBounds w_arith.V.SeparatingFormFamily

theorem core_size_succ_le_pow (S N : ℕ) : core_size_bound S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [core_size_bound]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (pow_mul_pow_mem N)).trans (Nat.pow_le_pow_left (by rw [pow_mul_pow_mem]; nlinarith) _)

theorem recursive_degree_bound_le_exponential (G c n : ℕ) : affine_recursive_degree_bound G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [affine_recursive_degree_bound, pow_zero]; omega
  | succ n ih =>
    rw [affine_recursive_degree_bound, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem tower_succ (h y : ℕ) : tower_1 (h + 1) y = tower_1 h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower_1, ih, tower_1]

theorem tower_add_le_tower_height_add (h y c : ℕ) : tower_1 h (y + c) ≤ tower_1 (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((tower_monotone h Nat.lt_two_pow_self).trans (tower_succ h _).ge).trans (ih _)

def counting_profile_condition {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → rooted_direction_relation h y 0 (s x) → rooted_direction_relation (h + j) y c (f x)

namespace counting_profile_condition
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : counting_profile_condition s j c f) (hj : j ≤ j') (hc : c ≤ c') : counting_profile_condition s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem hei_100 (h : counting_profile_condition s j c f) (hg : ∀ x, g x ≤ f x) : counting_profile_condition s j c g := fun k y x hy hx =>
  (h k y x hy hx).hei_100 (hg x)
theorem self : counting_profile_condition s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : counting_profile_condition s 0 n fun _ => n := fun _ _ _ _ _ =>
  filtered_model_lift_of_le_pow ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : counting_profile_condition s j c f) (hg : counting_profile_condition s j' c' g) : counting_profile_condition s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : counting_profile_condition s j c f) (hg : counting_profile_condition s j' c' g) : counting_profile_condition s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem counting_profile_pow {e : ℕ} (hf : counting_profile_condition s j c f) : counting_profile_condition s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : counting_profile_condition s j c f) (hg : counting_profile_condition s j' c' g) :
    counting_profile_condition s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  rooted_direction_relation.compare_scaled_points (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem counting_profile_condition_factorial (hf : counting_profile_condition s j c f) : counting_profile_condition s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).hei_100 fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem fg_adjoin_and_is_transcendence_basis (hf : counting_profile_condition s j c f) : counting_profile_condition s j c fun x => f x - g x := hf.hei_100 fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : counting_profile_condition t J C F) (hu : counting_profile_condition s j c fun x => t (u x)) :
    counting_profile_condition s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).prime_condition_change_point).filtered_model_lift_add
theorem pol_100 {F : ℕ → ℕ} (hF : counting_profile_condition (fun b => b) j c F) :
    counting_profile_condition (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ tower_1 (k + j) (y + c)) le_rfl).hei_100 ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.hei_100 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem height_parameter_estimate_1 (hf : counting_profile_condition s j c f) (hc : c ≤ 10 ^ 6) : counting_profile_condition s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((tower_monotone (k + j + 2) this).trans (tower_succ (k + j + 2) _).ge)
theorem cont_diff_at_complex_linear_apply {F : ℕ → ℕ} (hF : counting_profile_condition (fun b => b) J C F) (hf : counting_profile_condition s j c f) :
    counting_profile_condition s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem log_abs_eq_neg_weight_mul_ord (hf : counting_profile_condition s j c f) : counting_profile_condition s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : counting_profile_condition s j c f) (hg : counting_profile_condition s j' c' g) :
    counting_profile_condition s (max j' (j + 2)) (max c c' + 10) fun x => core_size_bound (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).hei_100 fun _ => (Nat.le_succ _).trans (core_size_succ_le_pow _ _)).mono (by omega) (by omega)
theorem coordinate_derivative_of_simple_root {u : α → ℕ} (hf : counting_profile_condition s j c f) (hg : counting_profile_condition s j' c' g) (hu : counting_profile_condition s J C u) :
    counting_profile_condition s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => affine_recursive_degree_bound (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).hei_100 fun _ => recursive_degree_bound_le_exponential _ _ _).mono (by omega) (by omega)
end counting_profile_condition

section
open IntegralPolynomialModel_1 IntegralPolynomialModel_1.FactorialBounds four_term_bounds

theorem identity_counting_profiles : counting_profile_condition (fun b => b) 0 60 number_field_integrality_bound ∧ counting_profile_condition (fun b => b) 0 60 log_height_coord_le_of_first_eq_one.twice_square_add_three_mul ∧
    counting_profile_condition (fun b => b) 0 60 polynomial_relation_condition_1.integral_extension_bound_5 ∧ counting_profile_condition (fun b => b) 0 60 integrality_bound ∧
    counting_profile_condition (fun b => b) 1 60 IntegralExtension_6.integral_extension_bound ∧ counting_profile_condition (fun b => b) 1 60 GeneratedField.adjoin_degree_square_add_bound ∧
    counting_profile_condition (fun b => b) 0 60 IntermediateFieldAdjunction.matrix_norm_scale ∧ counting_profile_condition (fun b => b) 1 60 IntegralSubfields.integral_degree_bound ∧
    counting_profile_condition (fun b => b) 1 60 valuation_exponent_bound ∧ counting_profile_condition (fun b => b) 1 60 field_extension_bound ∧ counting_profile_condition (fun b => b) 1 60 diagonal_growth_bound_2 := by
  delta number_field_integrality_bound log_height_coord_le_of_first_eq_one.twice_square_add_three_mul polynomial_relation_condition_1.integral_extension_bound_5 polynomial_relation_condition_1.valuation_complexity_bound_1 polynomial_relation_condition_1.embedding_bound
    polynomial_relation_condition_1.monic_completion_degree_bound polynomial_relation_condition_1.extension_degree_bound_3 integrality_bound IntegralExtension_6.integral_extension_bound GeneratedField.adjoin_degree_square_add_bound
    GeneratedField.augmented_adjoin_degree_bound GeneratedField.adjoin_generator_bound_add_self GeneratedField.adjoin_generator_bound
    GeneratedField.adjoin_bound IntermediateFieldAdjunction.matrix_norm_scale IntermediateFieldAdjunction.doubled_adjoin_degree_budget
    IntermediateFieldAdjunction.adjoin_degree_bound IntegralSubfields.integral_degree_bound IntegralSubfields.integral_degree_bound_4 IntegralSubfields.integral_height_bound_3 IntegralSubfields.integral_coordinate_budget
    IntegralSubfields.integral_coordinate_bound_1 valuation_exponent_bound diagonal_growth_bound_2 field_extension_bound finite_dimension_bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply counting_profile_condition.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact counting_profile_condition.self | exact counting_profile_condition.const _ | apply counting_profile_condition.add | apply counting_profile_condition.mul
        | apply counting_profile_condition.counting_profile_pow | apply counting_profile_condition.pow | apply counting_profile_condition.counting_profile_condition_factorial | apply counting_profile_condition.fg_adjoin_and_is_transcendence_basis
    all_goals decide

open counting_profile_condition in
theorem elimination_counting_profile : counting_profile_condition (fun b => b) 20 2000 cubic_place_bound := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := identity_counting_profiles
  have field : counting_profile_condition (fun b => b) 1 200 (IntegralExtension_6.integral_extension_bound_4 integrality_bound) :=
    ((hP.pol_100.comp hI).add hI).mono (by decide) (by decide)
  have values : counting_profile_condition (fun b => b) 2 130 logarithmic_cutoff :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have finite_index_system_data := (hF.comp u₁).add u₁
  have family : counting_profile_condition (fun b => b) 4 300 (RangeBounds.growth_composition_bound IntegralSubfields.integral_degree_bound logarithmic_cutoff) :=
    ((hF.comp finite_index_system_data).add finite_index_system_data).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : counting_profile_condition (fun b => b) 0 200 (nested_growth_majorant IntermediateFieldAdjunction.matrix_norm_scale) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : counting_profile_condition (fun b => b) 4 310 (combined_coordinate_bound (IntegralExtension_6.integral_extension_bound_4 integrality_bound)
      GeneratedField.adjoin_degree_square_add_bound IntermediateFieldAdjunction.matrix_norm_scale) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta cubic_place_bound
  generalize combined_coordinate_bound (IntegralExtension_6.integral_extension_bound_4 integrality_bound) GeneratedField.adjoin_degree_square_add_bound
    IntermediateFieldAdjunction.matrix_norm_scale = G at parts ⊢
  have step : counting_profile_condition (fun b => b) 4 312 (growth_bound G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).counting_profile_condition_factorial).mono
    (by decide) (by decide)

open counting_profile_condition in
theorem recursive_counting_profile {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : counting_profile_condition (fun b => b) 20 3000 G)
    (hT : counting_profile_condition (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    counting_profile_condition (fun b => b) (96 * s + 21) 0 (recursive_bound_with_fourfold_iterate G T s) := by
  induction s with
  | zero => exact hG.height_parameter_estimate_1 (by norm_num)
  | succ s ih =>
    have r : counting_profile_condition (fun b => b) _ _ fun b => recursive_bound_with_fourfold_iterate G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * recursive_bound_with_fourfold_iterate G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).height_parameter_estimate_1 (by norm_num)).mono (by omega) le_rfl
end

open four_term_bounds Loc Loc.RingBifiltration Loc.Sized_1 Loc.PolynomialMatrix_7 IndicatorDecomposition ideal_parameter_bound ideal_parameter_bound.weighted_degree_descent DifferentialExactness AnalyticPolynomial_1 in
theorem basic_counting_profiles : counting_profile_condition (fun b => b) 2 50 (kernel_vector_bound core_size_bound) ∧
    (counting_profile_condition (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => kernel_vector_bound_1 core_size_bound p.1 p.2) ∧ counting_profile_condition (fun b => b) 0 55 genus_degree_bound_1 ∧
    counting_profile_condition (fun b => b) 2 255 natural_growth_function ∧ counting_profile_condition (fun b => b) 2 2150 (local_height_majorant binary_degree_bound_1) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → counting_profile_condition (fun b => b) j c F' →
      (counting_profile_condition (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.hei_100 fun g => (e g).le)
  have f : counting_profile_condition (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := counting_profile_condition.self.hei_100 fun _ => Nat.le_add_right _ _
  have g : counting_profile_condition (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := counting_profile_condition.self.hei_100 fun _ => Nat.le_add_left _ _
  refine step 0 10 (binary_form_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (degree_threshold_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (trace_matrix_parameter_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (unary_matrix_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (polynomial_matrix_bound_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (polynomial_matrix_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (splitting_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (polynomial_matrix_size_bound_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (polynomial_complexity_bound_8.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (list_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (denominator_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (ideal_count_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (number_field_exponent_bound.eq_1 ideal_count_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (number_field_growth_bound_2.eq_1 ideal_count_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (genus_polynomial_size_bound.eq_1 recursive_polynomial_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (polynomial_degree_cutoff_1.eq_1 recursive_polynomial_degree_bound list_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (polynomial_height_cutoff.eq_1 recursive_polynomial_degree_bound (number_field_exponent_bound ideal_count_bound_1) (number_field_growth_bound_2 ideal_count_bound_1) list_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (matrix_card_bound_1.eq_1 recursive_polynomial_degree_bound (number_field_exponent_bound ideal_count_bound_1) (number_field_growth_bound_2 ideal_count_bound_1) list_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (auxiliary_degree_cutoff_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (polynomial_genus_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (kernel_vector_bound.eq_1 core_size_bound) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (polynomial_family_degree.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (triple_place_family_bound_lt_tower.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (genus_degree_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (factorial_two_pow_mul_self.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (integer_size_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (integral_degree_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (height_margin_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (integral_degree_bound_6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (prime_local_pole_data.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (iterated_height_majorant.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (height_margin_inequality.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (iterated_height_majorant_bound.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (local_height_majorant.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta kernel_vector_bound_1 polynomial_system_bound polynomial_index_count substitution_degree_bound factorial_add_self recursive_complexity_bound pullback_elimination_degree_bound degree_weight_bound_1 finite_place_index_1 polynomial_degree_bound_7 polynomial_degree_parameter
    try delta natural_growth_function arithmetic_complexity_bound degree_iteration_bound linear_height_polynomial_bound mul_106 period_growth_bound_1 PrimePolynomialFamily.bound rank_power_bound polynomial_degree_majorant
    apply counting_profile_condition.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact counting_profile_condition.self | exact counting_profile_condition.const _ | apply counting_profile_condition.add | apply counting_profile_condition.mul
        | apply counting_profile_condition.counting_profile_pow | apply counting_profile_condition.pow | apply counting_profile_condition.counting_profile_condition_factorial | apply counting_profile_condition.log_abs_eq_neg_weight_mul_ord | apply counting_profile_condition.elim
        | apply counting_profile_condition.coordinate_derivative_of_simple_root | (apply counting_profile_condition.cont_diff_at_complex_linear_apply; assumption) | delta binary_degree_bound_1 degree_scaled_generator_bound recursive_polynomial_degree_bound
    all_goals decide

open counting_profile_condition in
theorem counting_profile_combine {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : counting_profile_condition (fun b => b) j c z)
    (hT : counting_profile_condition (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    counting_profile_condition (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => four_term_bounds.comparison_size_bound z T p.1 p.2 := by
  have f := hz.comp (self.hei_100 fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.hei_100 fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open counting_profile_condition four_term_bounds in
theorem polynomial_bound_le_tower (d n : ℕ) : block_growth d n ≤ tower_1 (100 * (d + 1)) (d + n) := by
  obtain ⟨int_109, hH, hD, -, -, -, -, -, -, -, hF⟩ := identity_counting_profiles
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := basic_counting_profiles
  have hB : counting_profile_condition (fun b => b) 6 130 E.constantZero_1 := fun _ _ _ hy hx => filtered_model_lift_zero hy hx
  have hK : counting_profile_condition (fun b => b) 6 2510 (height_growth_function binary_degree_bound_1 natural_growth_function) := by
    delta height_growth_function Function.comp
    exact h₀.cont_diff_at_complex_linear_apply (h₂.cont_diff_at_complex_linear_apply (h₃.cont_diff_at_complex_linear_apply h₄))
  have hG := (((((hD.add int_109).add hH).add elimination_counting_profile).add (hK.comp hF)).add
    ((const 100).mul (counting_profile_pow (e := 5) (self.add (const 1))))).pol_100
  have hT := (const 2).mul (counting_profile_combine hF (counting_profile_combine h₄ (counting_profile_combine h₃ (counting_profile_combine h₂
    (T := fun g m => (E.constantZero_1 (kernel_vector_bound_1 core_size_bound g m) + 1) * kernel_vector_bound_1 core_size_bound g m) (((hB.cont_diff_at_complex_linear_apply h₁).add (const 1)).mul h₁)))))
  have h := recursive_counting_profile (T := fun b m => 2 * comparison_size_bound diagonal_growth_bound_2 (global_height_majorant E.constantZero_1 binary_degree_bound_1 natural_growth_function) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (filtered_model_lift_of_le_pow (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (tower_monotone (0 + (96 * d + 21) + 2) (by omega))).trans (tower_add_le_tower_height_add _ _ _)

end w_arith.exists_symplectic_action_with_shift.finite_set_log_bound

theorem w_arith.exists_symplectic_action_with_shift.abc_core_estimate : AbcStatement_1.arithmetic_condition_3 := fun d n F _ _ hF x h0 h1 =>
  (sharp_inequality_at_reciprocal_succ d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (finite_set_log_bound.polynomial_bound_le_tower d n)))

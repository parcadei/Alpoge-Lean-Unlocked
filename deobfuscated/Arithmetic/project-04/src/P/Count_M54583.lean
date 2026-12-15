import P.AevalPreservesCongruence_M69322

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem ten_variable_degree_induction (m0 : integer_exponent_data) (ad_cube_apply_eq_ad_apply : lie_word_functional_list) (number_field_polynomial_data_2 : analytic_index_list_1) (analytic_compatibility : number_field_polynomial_lifting) (algebra_identity_eq_1 : binary_map_lift_of_many_reductions) (f1 : constraint_indicator_product) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) {σ σ' : K →+* Alg_100} (hσ : σ ≠ σ') {a b c e : Alg_100}
    (eva_108 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ prime_degree_bounds_map_cast_int_matrix f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : HomogeneousBinaryMap K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, binary_map_height f x ≤ η * size f) → ∀ x ∈ T', binary_map_height f' x ≤ η * size f' := by
  obtain ⟨C₃, -, ad_cube_apply_eq_ad_apply⟩ := ad_cube_apply_eq_ad_apply de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : HomogeneousBinaryMap K de) v, v ≠ 0 → g.arithmeticAction_1 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K Alg_100 σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) eva_108 rel
  obtain ⟨g, -, g₂, g₃⟩ := number_field_polynomial_data_2 de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = WittCoordinateLift.aeval_preserves_congruence u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : WittCoordinateLift.aeval_preserves_congruence u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have h_loc_16061 : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    WittCoordinateLift.injective_matrix_action u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, prime_degree_bounds_map_cast_int_matrix g (WittCoordinateLift.aeval_preserves_congruence u x) = WittCoordinateLift.aeval_preserves_congruence u (prime_degree_bounds_map_cast_int_matrix f x) := fun x => by
    obtain ⟨c, hc, h⟩ := WittCoordinateLift.exists_nonzero_smul_of_common_image (WittCoordinateLift.mul_vec_ne_zero_coordinate u (WittCoordinateLift.reduction_ne_zero_of_even x))
    rw [prime_degree_bounds_map_cast_int_matrix, prime_degree_bounds_map_cast_int_matrix, WittCoordinateLift.action_coordinate_lift u (ne f _ (WittCoordinateLift.reduction_ne_zero_of_even x)), WittCoordinateLift.aeval_preserves_congruence, h, (m0 K de g).2.2.2.2.2.2.2.2,
      WittCoordinateLift.coordinate_lift_smul_2 (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := algebra_identity_eq_1 K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (prime_degree_bounds_map_cast_int_matrix f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := analytic_compatibility de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, h_loc_16061, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (WittCoordinateLift.reduction_ne_zero_of_even (l x))).1
    have a₂ : (fun j => K'.subtype (derivation_embedding_entry_1 (l x) j)) = derivation_embedding_entry_1 ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [derivation_embedding_entry_1]
    rw [a₂, hl x (h₀ x hx).1, WittCoordinateLift.aeval_preserves_congruence, (ad_cube_apply_eq_ad_apply K g _ (WittCoordinateLift.mul_vec_ne_zero_coordinate u (WittCoordinateLift.reduction_ne_zero_of_even x))).2.2.2.2.2,
      (g₃ _).2 (WittCoordinateLift.reduction_ne_zero_of_even x)] at a₁
    have a₃ : wed_100 f (derivation_embedding_entry_1 x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [binary_map_height_eq, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem app_100 {w s h C : ℝ} (tez_100 : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have wei_121 : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos wei_121 _) (pow_le_pow_right₀ tez_100 (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos wei_121 _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos wei_121 _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem scale_separation_estimates_1 {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem count_1 (exponent_condition : projection_extension_condition) {de E A W B : ℕ} {K : Type} [Field K] (f : HomogeneousBinaryMap K de) (ultrascale_bound_1 : HomogeneousBinaryMap K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (det_scaled_evaluation_matrix : de ≤ W) (matrix_bound_le_polynomial_bound : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).filter fun y => prime_degree_bounds_map_cast_int_matrix ultrascale_bound_1 y ≠ none).eraseNone)
    (total_degree_X_and_coeff_le_one : ((T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).filter fun y => prime_degree_bounds_map_cast_int_matrix ultrascale_bound_1 y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ prime_degree_bounds_map_cast_int_matrix f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f) with hT₁
  set has_normalized_inverse_data := T₁ \ X'.image some with h_le_2249
  have coordinate_transform : has_normalized_inverse_data.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← h_le_2249] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => prime_degree_bounds_map_cast_int_matrix ultrascale_bound_1 y ≠ none
    have a₄ := exponent_condition K _ ultrascale_bound_1 none (T₁.filter fun y => ¬ prime_degree_bounds_map_cast_int_matrix ultrascale_bound_1 y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => prime_degree_bounds_map_cast_int_matrix ultrascale_bound_1 y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ prime_degree_bounds_map_cast_int_matrix f x ∈ X'.image some) ∪
      (has_normalized_inverse_data ∪ has_normalized_inverse_data.biUnion fun y => T.filter fun x => prime_degree_bounds_map_cast_int_matrix f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : prime_degree_bounds_map_cast_int_matrix f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul has_normalized_inverse_data _ W fun y _ => (exponent_condition K de f y (T.filter fun x => prime_degree_bounds_map_cast_int_matrix f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans det_scaled_evaluation_matrix).trans (Nat.mul_le_mul_right _ coordinate_transform)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem valuation_specialization {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem number_field_bound_of_joint_filtration : LocalGeneratingSystemBounds → integer_exponent_data → lie_word_functional_list → analytic_index_list_1 → valued_number_field_extension_property → number_field_polynomial_lifting → binary_map_lift_of_many_reductions → projection_extension_condition → constraint_indicator_product → joint_observable_filtration → bin_100 → arithmetic_polynomial_condition_25 := by
  intro key m0 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 analytic_compatibility algebra_identity_eq_1 exponent_condition f1 f2 condition_of_index_lists de C hde hC sup K _ _ f T i W σ σ' hW h₀ log_height_le_of_size_bound
  have desc := @ten_variable_degree_induction m0 ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 analytic_compatibility algebra_identity_eq_1 f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, ad_cube_apply_eq_ad_apply⟩ := ad_cube_apply_eq_ad_apply de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (condition_of_index_lists de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have det_scaled_evaluation_matrix : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have singleton_height_bound_iff : 1024 ≤ W := by omega
  have polynomial_differentiation_condition_1 : finrank ℚ K ≤ W := by omega
  have h_le_2219 : 1 ≤ de := by omega
  have tez_100 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have log_104 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * hom_100 f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [log_104]; exact (mul_le_mul_of_nonneg_left log_height_le_of_size_bound (by linarith)).trans (le_of_eq (by ring))
  have dedekind_valuation_condition_1 : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : HomogeneousBinaryMap K de) v, v ≠ 0 → g.arithmeticAction_1 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro cont_diff_at_smul_fderiv_apply hσ exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨i₀, p₀⟩ := exists_uniform_valuation_bound_of_is_algebraic 9
  obtain ⟨i₁, p₁⟩ := exists_uniform_valuation_bound_of_is_algebraic 247
  obtain ⟨J, h_loc_17516⟩ := exists_uniform_valuation_bound_of_is_algebraic 413
  obtain ⟨P, lie_derivation_defects, complex_auxiliary_function_1, e₀, e₁, odd_box_size_mul_square, f670928, lie_adjoint_matrix⟩ := f2 W singleton_height_bound_iff
  obtain ⟨n₁, -, n₃, n₄, h_le_2987⟩ := scale_separation_estimates_1 singleton_height_bound_iff
  obtain ⟨ultrascale_bound_1, blo_104⟩ := core_condition_22 K de J f
  have small : ∀ y ∈ T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f), binary_map_height f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (cont_diff_at_smul_fderiv_apply y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) tez_100)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [binary_map_height_eq, prime_degree_bounds_map_cast_int_matrix, (ad_cube_apply_eq_ad_apply K f _ (ne f _ (WittCoordinateLift.reduction_ne_zero_of_even x))).2.2.2.2.2, (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 det_scaled_evaluation_matrix) (cont_diff_at_smul_fderiv_apply x hx) (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even x)).2.1 (Nat.cast_nonneg _)
  have lie_representation_subquotient : ∀ x ∈ ((T ∪ T.image (prime_degree_bounds_map_cast_int_matrix f)).filter fun y => prime_degree_bounds_map_cast_int_matrix ultrascale_bound_1 y ≠ none).eraseNone, f.arithmeticAction_1^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * wed_100 f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [prime_degree_bounds_map_cast_int_matrix, blo_104, derivation_embedding_entry_1, adapted_coordinate_lift, if_pos h]), ?_⟩
    rw [log_104, odd_box_size_mul_square, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [binary_map_height_eq, derivation_embedding_entry_1] at a
    exact app_100 tez_100 s0 hC a
  obtain ⟨a, b, c, e, eva_108, X', hX', total_degree_X_and_coeff_le_one, rel⟩ := key K σ σ' P _ _ _ (lie_derivation_defects.symm ▸ Nat.pow_le_pow_left polynomial_differentiation_condition_1 2) dedekind_valuation_condition_1
    (by rw [f670928, complex_auxiliary_function_1, Nat.cast_pow]; exact exists_rational_intertwiner_of_weight_vanishing)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (odd_box_size_mul_square.trans h_loc_17516.symm) lie_representation_subquotient)
  have eq_zero_of_forall_lie_eq_zero := count_1 exponent_condition f ultrascale_bound_1 h_le_2219 (Nat.one_le_pow _ _ h_le_2219) det_scaled_evaluation_matrix (h_loc_17516.le.trans n₁) n₃ T hX'
    (total_degree_X_and_coeff_le_one.trans (Nat.add_le_add_left lie_adjoint_matrix _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ prime_degree_bounds_map_cast_int_matrix f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (valuation_specialization eq_zero_of_forall_lie_eq_zero hc det_scaled_evaluation_matrix n₄ h_le_2987)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ eva_108 rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact eq_zero_of_forall_lie_eq_zero,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end NumberFieldPolynomials_1.RationalBoxApproximation

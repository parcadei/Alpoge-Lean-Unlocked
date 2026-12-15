import P.WedgeDerivativePullbackSmul_M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace WittCoordinateLift
variable {K : Type} [Field K]

theorem reduction_ne_zero_of_even (x : Option K) : derivation_embedding_entry_1 x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

theorem adapted_lift_embedding (x : Option K) : adapted_coordinate_lift (derivation_embedding_entry_1 x) = x := by cases x <;> simp [adapted_coordinate_lift, derivation_embedding_entry_1]

theorem coordinate_lift_smul_2 {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : adapted_coordinate_lift (c • v) = adapted_coordinate_lift v := by
  simp [adapted_coordinate_lift, hc, mul_div_mul_left]

theorem exists_nonzero_smul_of_common_image {v : Fin 2 → K} (wed_100 : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ derivation_embedding_entry_1 (adapted_coordinate_lift v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => wed_100 (funext fun i => by fin_cases i <;> simp [h, h0])
    exact ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i => by fin_cases i <;> simp [adapted_coordinate_lift, derivation_embedding_entry_1, h, h0]⟩
  · exact ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i => by fin_cases i <;> simp [adapted_coordinate_lift, derivation_embedding_entry_1, h, div_eq_inv_mul]⟩

theorem presentation_support_restriction (u : GL (Fin 2) K) (v : Fin 2 → K) : (u⁻¹).1.mulVec (u.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem mul_vec_ne_zero_coordinate (u : GL (Fin 2) K) {v : Fin 2 → K} (wed_100 : v ≠ 0) : u.1.mulVec v ≠ 0 := fun h =>
  wed_100 (by rw [← presentation_support_restriction u v, h, Matrix.mulVec_zero])

def aeval_preserves_congruence (u : GL (Fin 2) K) (x : Option K) : Option K := adapted_coordinate_lift (u.1.mulVec (derivation_embedding_entry_1 x))

theorem action_coordinate_lift (u : GL (Fin 2) K) {v : Fin 2 → K} (wed_100 : v ≠ 0) : aeval_preserves_congruence u (adapted_coordinate_lift v) = adapted_coordinate_lift (u.1.mulVec v) := by
  obtain ⟨c, hc, h⟩ := exists_nonzero_smul_of_common_image wed_100
  rw [aeval_preserves_congruence, h, Matrix.mulVec_smul, coordinate_lift_smul_2 hc]

theorem injective_matrix_action (u : GL (Fin 2) K) : Function.Injective (aeval_preserves_congruence u) :=
  Function.LeftInverse.injective (g := aeval_preserves_congruence u⁻¹) fun x => by
    rw [aeval_preserves_congruence.eq_1 u, action_coordinate_lift _ (mul_vec_ne_zero_coordinate u (reduction_ne_zero_of_even x)), presentation_support_restriction, adapted_lift_embedding]

end WittCoordinateLift

theorem condition_of_index_lists : lie_word_functional_list → analytic_index_list_1 → bin_100 := by
  intro ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 de hde K _ _ f T
  obtain ⟨C, -, ad_cube_apply_eq_ad_apply⟩ := ad_cube_apply_eq_ad_apply de hde
  have i0 : 0 ≤ ⨅ u : GL (Fin 2) K, binary_pair_height de (transform_binary_pair_1 u f.F f.G) := Real.iInf_nonneg fun _ => logHeight_nonneg _
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ u : GL (Fin 2) K, binary_pair_height de (transform_binary_pair_1 u f.F f.G)))
  obtain ⟨g, h₁, h₂, h₃⟩ := number_field_polynomial_data_2 de hde K f u
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  refine ⟨le_add_of_nonneg_right i0, g, T.image (WittCoordinateLift.aeval_preserves_congruence u), h₂, ?_, card_image_of_injective _ (WittCoordinateLift.injective_matrix_action u),
    fun x' hx' => ?_⟩
  · rw [h₁, h₂, size]; linarith
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    refine ⟨x, hx, ?_⟩
    rw [binary_map_height_eq, binary_map_height_eq, WittCoordinateLift.aeval_preserves_congruence, (ad_cube_apply_eq_ad_apply K g _ (WittCoordinateLift.mul_vec_ne_zero_coordinate u (WittCoordinateLift.reduction_ne_zero_of_even x))).2.2.2.2.2,
      (h₃ _).2 (WittCoordinateLift.reduction_ne_zero_of_even x)]

theorem coordinate_reduction_hom : constraint_indicator_product := by
  intro K L _ _ σ σ' a b c e X hX eva_108 h
  obtain ⟨p, hp, q, hq, r, hr, exists_coordinate_slice_degree_lt_three, pr, exists_positive_trace_ratio⟩ := two_lt_card.1 hX
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 exists_positive_trace_ratio) (sub_ne_zero.2 exists_coordinate_slice_degree_lt_three.symm)) (sub_ne_zero.2 pr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x hx t ht => ?_⟩
  have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [adapted_coordinate_lift, v0, v1] at ht
  split_ifs at ht with h0
  obtain rfl := Option.some.inj ht
  have z : (!![σ x * σ' x, σ x, σ' x, 1; σ p * σ' p, σ p, σ' p, 1; σ q * σ' q, σ q, σ' q, 1; σ r * σ' r, σ r, σ' r, 1] :
      Matrix (Fin 4) (Fin 4) L).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![a, b, c, e], fun h0 => eva_108
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination h x hx
    · linear_combination h p hp
    · linear_combination h q hq
    · linear_combination h r hr
  rw [map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero σ).2 h0) ((_root_.map_ne_zero σ').2 h0)]
  simp only [map_mul, map_sub]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at z
  first | linear_combination z | linear_combination -z

theorem map_ring_bifiltration_exp_mul_exp : arithmetic_polynomial_condition_5 → ari_100 → arithmetic_polynomial_condition_25 → bin_100 → ∀ de, submodule_growth_condition de := by
  intro number_field_eq fin_102 number_field_bound_of_joint_filtration condition_of_index_lists de hde exi_138
  obtain ⟨C, hC, sup⟩ := number_field_eq de hde
  obtain ⟨c₀, ha⟩ := fin_102 de C hde hC sup exi_138
  have hb := number_field_bound_of_joint_filtration de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have exists_preimage_of_mem_degree_zero : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  refine ⟨2 * A, by omega, ?_⟩
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : HomogeneousBinaryMap K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, binary_map_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 by
    intro K _ _ f T hT
    exact_mod_cast h _ K f T rfl fun x hx => by simpa using hT x hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := condition_of_index_lists de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, binary_map_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have eventually_zero_of_wronskian_eq_zero : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right eventually_zero_of_wronskian_eq_zero hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have cont_diff_at_smul_fderiv_apply : ∀ x ∈ T, binary_map_height f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 eventually_zero_of_wronskian_eq_zero) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases exists_rational_intertwiner_of_weight_vanishing : ∀ σ σ' : K →+* Alg_100, σ ≠ σ' → ¬ WronskianValuationBounds σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ cont_diff_at_smul_fderiv_apply exists_rational_intertwiner_of_weight_vanishing
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨σ, σ', hσ, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ cont_diff_at_smul_fderiv_apply hσ exists_rational_intertwiner_of_weight_vanishing with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have h_lt_1287 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (condition_of_index_lists de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos h_lt_1287 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

end NumberFieldPolynomials_1.RationalBoxApproximation

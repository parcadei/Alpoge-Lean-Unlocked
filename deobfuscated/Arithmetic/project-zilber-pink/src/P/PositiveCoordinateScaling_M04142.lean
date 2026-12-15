import Mathlib
import P.NumberFieldCoordinateConditions_M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

noncomputable section

namespace ClearingDenominators

theorem exists_int_cast_of_den_dvd (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem is_integral_mul_of_scaled_coeff (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => exists_int_cast_of_den_dvd (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem subspace_weight_zero_of_residue_zero (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : projective_residue_value θ z w = 0) :
    subspace_weight θ z w = 0 := by
  unfold projective_residue_value at h
  have hz : complex_factor z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : complex_factor w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem positive_ratio_smul (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem positive_coordinate_scaling (h_le_377 : polynomial_differentiability_condition_3) (h_le_5644 : differential_polynomial_relation) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (h_loc_19016 : ∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • sq_le_sum_norm_pow_sq a c) (h2 : θ ![0, 0, 1] = mu • sq_le_sum_norm_pow_sq a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, projective_residue_value θ z w = 0 → mobius_relation g w z := by
  have polynomial_condition_6 := (h_le_377 θ lam mu a c a' c' h_loc_19016 hl hm h1 h2).1
  have h_ne_zero_699 : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at polynomial_condition_6
    norm_num at polynomial_condition_6
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' h_ne_zero_699
  obtain ⟨D, g, hD, hg⟩ := is_integral_mul_of_scaled_coeff !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have h_loc_15041 := subspace_weight_zero_of_residue_zero θ z w hz
  rw [h_le_5644 θ lam mu a c a' c' h_loc_19016 hl hm h1 h2 z w] at h_loc_15041
  have h_loc_11375 : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have combine_arithmetic_bounds := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 h_loc_15041).resolve_left h_loc_11375)
  have h_loc_6968 : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff h_loc_6968).1 (sub_eq_zero.1 combine_arithmetic_bounds)
  have mem_bot_of_is_algebraic : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have dif_105 : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h_ne_zero_699))))
    rw [← dif_105] at hpos
    exact_mod_cast hpos
  · rw [mem_bot_of_is_algebraic, mem_bot_of_is_algebraic, mem_bot_of_is_algebraic, mem_bot_of_is_algebraic]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem first_axis_eq_smul (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem last_axis_eq_smul (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end ClearingDenominators

open ClearingDenominators

theorem residue_derivation_condition (h_le_2024 : rational_coordinate_triples_closed_under_combine) (h_le_2638 : differential_polynomial_condition_4) (h_loc_16653 : derivative_condition) {n : ℕ} (X : ResidueDerivationData n) : residue_derivation_condition_1 X := by
  intro i hi p
  obtain ⟨⟨h_mem_1711, scaled_corrections_mem_valuation_subring, h_le_1058, hg1, e1, he1, hx1⟩, ⟨h_loc_19751, BinaryPolynomial_1, h_loc_17390, hg2, e2, intertwine_transformed_operator, hx2⟩⟩ := h_loc_16653 n X i hi
  have m1 := h_le_2638 n X h_mem_1711 scaled_corrections_mem_valuation_subring h_le_1058 hg1
  have dot_product_singleton_words := h_le_2638 n X h_loc_19751 BinaryPolynomial_1 h_loc_17390 hg2
  obtain ⟨-, log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, h_loc_19016⟩ := h_le_2024 n X.α0 X.S0
  refine ⟨(p 0 / e1) • rational_differential_coordinates h_mem_1711 scaled_corrections_mem_valuation_subring X.S0 + ((p 1 / (2 * e1 * e2)) •
      combine_triples (rational_differential_coordinates h_mem_1711 scaled_corrections_mem_valuation_subring X.S0) (rational_differential_coordinates h_loc_19751 BinaryPolynomial_1 X.S0) + (p 2 / e2) • rational_differential_coordinates h_loc_19751 BinaryPolynomial_1 X.S0),
    log_height_add_le_of_finrank_le _ (aeval_smul_of_homogeneous_2 _ _ m1) _ (log_height_add_le_of_finrank_le _ (aeval_smul_of_homogeneous_2 _ _ (h_loc_19016 _ m1 _ dot_product_singleton_words)) _ (aeval_smul_of_homogeneous_2 _ _ dot_product_singleton_words)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, combine_triples, hx1, hx2]
  have h1 := he1.ne'
  have h2 := intertwine_transformed_operator.ne'
  ext j; fin_cases j <;> simp [exists_integral_commutator_expansion] <;> field_simp

theorem differential_condition_of_finite_data (h_le_2024 : rational_coordinate_triples_closed_under_combine) (h_le_2638 : differential_polynomial_condition_4) (h_loc_16653 : derivative_condition) : rational_triple_projection_surjectivity :=
  fun _ X => residue_derivation_condition h_le_2024 h_le_2638 h_loc_16653 X

theorem admissible_forms_of_finite_conditions (h_le_2024 : rational_coordinate_triples_closed_under_combine) (h_le_2638 : differential_polynomial_condition_4) (h_loc_16653 : derivative_condition) (h_loc_1004 : independence_of_separating_triples) (h_lt_978 : differential_specialization_condition_1) (h_le_377 : polynomial_differentiability_condition_3)
    (h_le_5644 : differential_polynomial_relation) (abv_100 : projective_modification_condition) : holds_for_admissible_forms := by
  intro n C α0 S0 h_loc_8341 eva_108 hsub
  let X : ResidueDerivationData n := ⟨C, α0, S0, h_loc_8341, eva_108, hsub⟩
  have h_loc_14536 : residue_derivation_condition_1 X := residue_derivation_condition h_le_2024 h_le_2638 h_loc_16653 X
  by_cases szp_100 : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (h_loc_1004 n X h_loc_14536 szp_100)
  right
  push Not at szp_100
  obtain ⟨i, hi, k, hk, hik, hz⟩ := szp_100
  obtain ⟨θ, h_arg_115, hθ⟩ := h_lt_978 n X h_loc_14536 i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨h_mem_1711, scaled_corrections_mem_valuation_subring, h_le_1058, hg1, e1, he1, hx1⟩, ⟨h_loc_19751, BinaryPolynomial_1, h_loc_17390, hg2, e2, intertwine_transformed_operator, hx2⟩⟩ := h_loc_16653 n X i hi
  have t1 : ((scaled_corrections_mem_valuation_subring.e k : ℕ) : ℚ) • sq_le_sum_norm_pow_sq (h_mem_1711 k 0 0 : ℚ) (h_mem_1711 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (h_le_2638 n X h_mem_1711 scaled_corrections_mem_valuation_subring h_le_1058 hg1)
    rw [hx1, first_axis_eq_smul] at this
    exact this
  have t2 : ((BinaryPolynomial_1.e k : ℕ) : ℚ) • sq_le_sum_norm_pow_sq (h_loc_19751 k 0 0 : ℚ) (h_loc_19751 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (h_le_2638 n X h_loc_19751 BinaryPolynomial_1 h_loc_17390 hg2)
    rw [hx2, last_axis_eq_smul] at this
    exact this
  obtain ⟨hl, h1⟩ := positive_ratio_smul θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := positive_ratio_smul θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 intertwine_transformed_operator _ t2
  obtain ⟨g, hg⟩ := positive_coordinate_scaling h_le_377 h_le_5644 θ _ _ _ _ _ _ h_arg_115 hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (abv_100 n X i hi k hk hik θ h_arg_115 hθ u hu)⟩

theorem differential_polynomial_of_finite_bounds (h_le_2024 : rational_coordinate_triples_closed_under_combine) (h_le_2638 : differential_polynomial_condition_4) (h_loc_16653 : derivative_condition) (h_loc_1004 : independence_of_separating_triples) (h_lt_978 : differential_specialization_condition_1) (h_le_377 : polynomial_differentiability_condition_3)
    (h_le_5644 : differential_polynomial_relation) (abv_100 : projective_modification_condition) : differential_vanishing_condition :=
  admissible_forms_of_finite_conditions h_le_2024 h_le_2638 h_loc_16653 h_loc_1004 h_lt_978 h_le_377 h_le_5644 abv_100

theorem finite_matrix_bound_of_group_conditions (h_le_8729 : differential_specialization_condition) (h1b : polynomial_differential_condition_2) (h_loc_23523 : polynomial_derivative_condition_6) (h_prime_12 : differential_comparison_condition_2) (h_loc_7839 : derivative_growth_bound) (h2 : two_mul_I_ne_zero)
    (h3a : differential_polynomial_condition_9) (h_le_2024 : rational_coordinate_triples_closed_under_combine) (h_le_2638 : differential_polynomial_condition_4) (h_loc_16653 : derivative_condition) (h_loc_20182 : invariant_rational_triple_submodule_eq_top) (h_loc_1004 : independence_of_separating_triples) (h_lt_978 : differential_specialization_condition_1)
    (h_le_377 : polynomial_differentiability_condition_3) (h_le_5644 : differential_polynomial_relation) (h_loc_9234 : push_action_and_coordinate_equivariance) (h_loc_9639 : intertwines_modular_push) (h_loc_7979 : differential_relation_hypothesis) (abv_100 : projective_modification_condition) : differential_polynomial_property :=
  ⟨⟨h_le_8729, h1b, h_loc_23523, h_prime_12, h_loc_7839⟩, h2, ⟨h3a, h_le_2024, h_le_2638, h_loc_16653, differential_condition_of_finite_data h_le_2024 h_le_2638 h_loc_16653⟩, ⟨h_loc_20182, h_loc_1004, h_lt_978⟩,
    ⟨h_le_377, h_le_5644, h_loc_9234, h_loc_9639, h_loc_7979⟩, abv_100, differential_polynomial_of_finite_bounds h_le_2024 h_le_2638 h_loc_16653 h_loc_1004 h_lt_978 h_le_377 h_le_5644 abv_100⟩

end

end EllipticFunctionArithmetic.I

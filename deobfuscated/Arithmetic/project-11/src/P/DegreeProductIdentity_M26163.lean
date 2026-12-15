import P.CoeffCoefficientDerivative_M02211
import P.FgAdjoinAndIsTranscendenceBasis_M52566
import P.FgAdjoinAndIsTranscendenceBasis_M51297

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem degree_product_identity {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem prime_degree_sum_le {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    prime_power_degree_bound p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (prime_power_degree_bound p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + prime_power_degree_bound p a N := by
  zify [hN, hD]
  simp only [prime_power_degree_bound]
  push_cast
  ring

private theorem prime_degree_rearranged_le {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ prime_power_degree_bound p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        prime_power_degree_bound p a N) :
    p * (a * (N - 1) * (N - 1)) + (prime_power_degree_bound p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + prime_power_degree_bound p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [prime_power_degree_bound]
  push_cast
  ring

theorem curve_polynomial_estimate : Curves_1.ideal_neighborhood_eval_nonvanishing := by
  intro p _ K _ _ _ a N chart_arithmetic_condition C0 b hL _ hA q qs definable_chart_fiber_condition R R' h_loc_4793 h_loc_22687 hq hqs hqt
  obtain ⟨α, β, lam, h_loc_18421⟩ := hL.exists_orthogonal_tripotent_decomposition
  have complex_function_pairing := h_loc_18421.singular_etale_chart_2
  obtain ⟨harnack_imaginary_part, hN2, hmonic, exists_weighted_homogeneous_monic_relation, hwG, -, -, h_arg_6453, hwb, h_arg_1608, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hmono, hdt, has_deriv_at_radial_eval, height_ratio_le, h_loc_13343, -⟩ := Curves_1.number_field_polynomial_hypothesis_holds_3 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_loc_14722 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_1123 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have dimension_eq : (a + 1) * p ≤ prime_power_degree_bound p a N :=
      by simp only [prime_power_degree_bound]; nlinarith
  have h_loc_7286 : 2 * p ≤ prime_power_degree_bound p a N := by simp only [prime_power_degree_bound]; nlinarith
  have h_loc_17525 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have dimension_eq_1 := prime_degree_sum_le hN1 dimension_eq
  have h_le_469 : 2 * p ≤ p * (a * N * (N - 1)) + prime_power_degree_bound p a N := by omega
  have polynomial_data_16 := prime_degree_rearranged_le hN1 h_loc_14722 dimension_eq h_le_469
  have submodule_norm_bounds := degree_product_identity (a := a) hN1
  simp only [auxiliary_polynomial_algebra_element]
  unfold polynomial_congruence_condition_2 at h_loc_22687
  generalize h_loc_2815 : chart_arithmetic_condition.map (MvPolynomial.map (witt_constant_coeff (p := p) (K := K))) = extended_automorphy_subgroup at *
  generalize hG : Curves_1.atlas_endomorphism extended_automorphy_subgroup = G at *
  generalize hc : ternary_to_bivariate C0 = c at *
  generalize hΔ : tripotent_polynomial (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup)) = Δ at *
  generalize hD : prime_power_degree_bound p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_loc_19195 : a * (N - 1) * (N - 1) = antilinear_part_eq at *
  generalize hk : ideal_degree_bound_2 p N = k at *
  have h_le_656 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_loc_17525 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h_loc_17638 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a m u :=
      fun h hu => h ▸ hu
  have weight_add_degree_le : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a m u :=
    fun h hu => hmono _ _ _ h hu
  have h_loc_23562 : ∀ {n m : ℕ} {u v : K[X][X]}, iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a m v →
      iterated_polynomial_condition_1 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu wed_100 => h_loc_17638 (by push_cast; ring) (hmul _ _ _ _ hu wed_100)
  have h_loc_8468 : ∀ {n : ℕ} {u v : K[X][X]}, iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a n v → iterated_polynomial_condition_1 a n (u - v) :=
    fun hu wed_100 => (log_height_add_le_of_finrank_le _ _ _ hu wed_100).2
  have h_loc_24498 : iterated_polynomial_condition_1 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_loc_15955 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using h_loc_24498
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_loc_23562 ih hu
  have h_loc_5257 : iterated_polynomial_condition_1 a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    h_loc_17638 (by push_cast [Nat.cast_sub dimension_eq]; ring) hqs
  have h_loc_22299 : iterated_polynomial_condition_1 a ((D - 2 * p : ℕ) : ℤ) definable_chart_fiber_condition := h_loc_17638
      (by push_cast [Nat.cast_sub h_loc_7286]; ring) hqt
  have h_le_3292 : iterated_polynomial_condition_1 a (antilinear_part_eq : ℕ) b := h_loc_17638 (by rw [← h_loc_19195]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have hle_103 : iterated_polynomial_condition_1 a ((p * (a * N) : ℕ) : ℤ) c := h_loc_17638 (by push_cast; ring) hwc
  have h_le_4422 : iterated_polynomial_condition_1 a ((a * N : ℕ) : ℤ) G := h_loc_17638 (by push_cast; ring) hwG
  have h_loc_11898 : iterated_polynomial_condition_1 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h_loc_17638 (by push_cast [Nat.cast_sub h_le_1123]; ring) (has_deriv_at_radial_eval _ _ h_le_4422)
  have h_loc_11085 : iterated_polynomial_condition_1 a ((a * N - 1 : ℕ) : ℤ) (differentiate_coefficients G) :=
    h_loc_17638 (by push_cast [Nat.cast_sub h_loc_14722]; ring) (hdt _ _ h_le_4422)
  have h_ne_zero_5 : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h_arg_6453
    omega
  have h_mem_1866 : iterated_polynomial_condition_1 a (δ : ℕ) (C Δ) := by
    have h' := (h_loc_13343 ((0 : ℕ) : ℤ) Δ 1 h_ne_zero_5).2 h_loc_24498
    rw [mul_one, h_arg_6453] at h'
    exact h_loc_17638 (by simp) h'
  have h_mem_710 : iterated_polynomial_condition_1 a ((p * δ + D : ℕ) : ℤ) R := by
    refine weight_add_degree_le ?_ h_loc_22687.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have h_loc_21173 : iterated_polynomial_condition_1 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine weight_add_degree_le ?_ h_loc_22687.2
    push_cast [Nat.cast_sub h_le_469]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, h_arg_829⟩ := h_arg_1608
  have h_loc_23430 : iterated_polynomial_condition_1 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : iterated_polynomial_condition_1 a (δ : ℕ) (C Δ - b * derivative G) :=
      h_loc_8468 h_mem_1866 (h_loc_17638 (by rw [submodule_norm_bounds]) (h_loc_23562 h_le_3292 h_loc_11898))
    have h' := (height_ratio_le N _ G _ hmonic exists_weighted_homogeneous_monic_relation hwG hnum).2
    rw [h_arg_829, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_loc_17638 (by push_cast [Nat.cast_sub h_loc_17525]; ring) h'
  obtain ⟨h1, h_le_3732⟩ := h_loc_4793.1
  have h_loc_3278 : iterated_polynomial_condition_1 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : iterated_polynomial_condition_1 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_loc_23562 (h_loc_15955 p h_mem_1866) hq
    have t2 : iterated_polynomial_condition_1 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      weight_add_degree_le (by rw [← dimension_eq_1]; push_cast; linarith) (h_loc_23562 (h_loc_23562 (h_loc_15955 p h_le_3292) hle_103) h_loc_5257)
    have h' := (height_ratio_le N _ G _ hmonic exists_weighted_homogeneous_monic_relation hwG (h_loc_8468 (h_loc_8468 t1 t2) h_mem_710)).2
    rw [h_le_3732, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_loc_17638 (by push_cast [Nat.cast_sub (le_trans h_le_656 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_loc_110⟩ := h_loc_4793.2
  have h_loc_12647 : iterated_polynomial_condition_1 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : iterated_polynomial_condition_1 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * definable_chart_fiber_condition) := by
      rw [C_pow]
      exact h_loc_17638 (by congr 1; omega) (h_loc_23562 (h_loc_15955 p h_mem_1866) h_loc_22299)
    have t2 : iterated_polynomial_condition_1 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * differentiate_coefficients G ^ p * qs) :=
      h_loc_17638 (by rw [← polynomial_data_16]; push_cast; ring) (h_loc_23562 (h_loc_23562 (h_loc_15955 p h_le_3292) (h_loc_15955 p h_loc_11085)) h_loc_5257)
    have h' := (height_ratio_le N _ G _ hmonic exists_weighted_homogeneous_monic_relation hwG (h_loc_8468 (h_loc_8468 t1 t2) h_loc_21173)).2
    rw [h_loc_110, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_loc_17638 (by push_cast [Nat.cast_sub h_le_656]; ring) h'
  have hCF : weighted_homogeneous_coefficients a (a * N) extended_automorphy_subgroup := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [complex_function_pairing.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact complex_function_pairing.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [complex_function_pairing.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_loc_8536 := hCF.derivative_coeff_bound
  have h_loc_12321 : (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup)).IsHomogeneous δ := by
    have h' := homogeneous_residue_specialization complex_function_pairing h_loc_8536.1 h_loc_8536.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h_le_1123, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (constant_degree_atlas K (flatten_trivariate extended_automorphy_subgroup)) =
        ξ (0, 0) ^ (a * N) * bivariate_eval G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (constant_degree_atlas K (MvPolynomial.pderiv 1 (flatten_trivariate extended_automorphy_subgroup))) =
        ξ (0, 0) ^ (a * N - a) *
          bivariate_eval (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (constant_degree_atlas K (MvPolynomial.pderiv 2 (flatten_trivariate extended_automorphy_subgroup))) =
        ξ (0, 0) ^ (a * N - 1) * bivariate_eval (differentiate_coefficients G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (constant_degree_atlas K C0) =
        ξ (0, 0) ^ (p * (a * N)) * bivariate_eval c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative
          extended_automorphy_subgroup)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_homogeneous_chart hCF ξ hx, hG]
    · rw [trivariate_pderiv_middle, eval_homogeneous_chart h_loc_8536 ξ hx, atlas_map_derivative, hG]
    · rw [trivariate_pderiv_last, eval_homogeneous_chart hCF.degree_bound_pred ξ hx, atlas_map_coefficient_derivative, hG]
    · rw [eval_homogeneous_ternary hL.is_weighted_homogeneous_of_mem ξ hx, hc]
    · rw [eval_renamed_binary h_loc_12321 ξ hx, hΔ]
  have polynomial_condition_6 := hL.witt_eval
  rw [trivariate_map, h_loc_2815] at polynomial_condition_6
  have h_loc_11706 := block_matrix_derivative_identity C0 (trivariate_weighted_homogeneous hCF)
  rw [← polynomial_condition_6] at h_loc_11706
  set singleton_height_bound_iff := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_coordinate_triple p K)
      (flatten_trivariate chart_arithmetic_condition)).coeff 1
  set h_loc_15755 := constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup)))
  set eventually_zero_of_wronskian_eq_zero := constant_degree_atlas K (flatten_trivariate extended_automorphy_subgroup)
  set complex_vector_locus := constant_degree_atlas K (MvPolynomial.pderiv 1 (flatten_trivariate extended_automorphy_subgroup))
  set vanishing_order_transform := constant_degree_atlas K (MvPolynomial.pderiv 2 (flatten_trivariate extended_automorphy_subgroup))
  set x0 : polynomial_algebra K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have h_loc_5482 : h_loc_15755 - transform_at_variable a antilinear_part_eq b * complex_vector_locus = eventually_zero_of_wronskian_eq_zero * transform_at_variable a (δ - a * N) hb1 := by
    refine ext_of_eval_ne_zero_coordinate ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, specialize_coefficients, -, -, h_loc_13579⟩ := ev ξ hx
    have h_loc_18154 := congrArg (fun u => bivariate_eval u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_arg_829
    simp only [eval_nested_polynomial_sub, laurent_eval_mul, eval_rat_func_const] at h_loc_18154
    rw [map_sub, map_mul, map_mul, h_loc_13579, specialize_coefficients, e0, eval_weighted_homogenization_1 h_le_3292 ξ hx, eval_weighted_homogenization_1 h_loc_23430 ξ hx]
    set x := ξ (0, 0)
    have shifted_commutator_sandwich_eq_zero : x ^ antilinear_part_eq * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, submodule_norm_bounds]
    have mul_106 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' h_loc_17525]
    linear_combination x ^ δ * h_loc_18154 - (bivariate_eval b _ _ * bivariate_eval (derivative G) _ _) * shifted_commutator_sandwich_eq_zero -
      (bivariate_eval G _ _ * bivariate_eval hb1 _ _) * mul_106
  have hB1 : h_loc_15755 ^ p * transform_at_variable a D q - x0 ^ p * transform_at_variable a antilinear_part_eq b ^ p * transform_at_variable a (D - (a
      + 1) * p) qs *
      constant_degree_atlas K C0 - transform_at_variable a (p * δ + D) R = eventually_zero_of_wronskian_eq_zero * transform_at_variable a (p * δ + D - a * N) h1 :=
          by
    refine ext_of_eval_ne_zero_coordinate ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, assemble_modular_levels, h_loc_13579⟩ := ev ξ hx
    have h_loc_18154 := congrArg (fun u => bivariate_eval u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_le_3732
    simp only [eval_nested_polynomial_sub, laurent_eval_mul, eval_nested_pow, eval_rat_func_const, Polynomial.eval_pow] at h_loc_18154
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_loc_13579, e0, assemble_modular_levels, eval_weighted_homogenization_1 hq ξ hx, eval_weighted_homogenization_1 h_le_3292 ξ hx, eval_weighted_homogenization_1 h_loc_5257 ξ hx,
      eval_weighted_homogenization_1 h_mem_710 ξ hx, eval_weighted_homogenization_1 h_loc_3278 ξ hx]
    set x := ξ (0, 0)
    have shifted_commutator_sandwich_eq_zero : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have mul_106 : x ^ p * (x ^ antilinear_part_eq) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← dimension_eq_1]
      ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * h_loc_18154 + (Δ.eval _ ^ p * bivariate_eval q _ _) * shifted_commutator_sandwich_eq_zero -
      (bivariate_eval b _ _ ^ p * bivariate_eval qs _ _ * bivariate_eval c _ _) * mul_106 - (bivariate_eval G _ _ * bivariate_eval h1 _ _) *
          ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have submodule_independence : h_loc_15755 ^ p * transform_at_variable a (D - 2 * p) definable_chart_fiber_condition - transform_at_variable a antilinear_part_eq b ^ p * transform_at_variable a (D -
      (a + 1) * p) qs *
      vanishing_order_transform ^ p - transform_at_variable a (p * δ + D - 2 * p) R' = eventually_zero_of_wronskian_eq_zero * transform_at_variable a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine ext_of_eval_ne_zero_coordinate ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, specialize_integer_variables, -, h_loc_13579⟩ := ev ξ hx
    have h_loc_18154 := congrArg (fun u => bivariate_eval u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_loc_110
    simp only [eval_nested_polynomial_sub, laurent_eval_mul, eval_nested_pow, eval_rat_func_const, Polynomial.eval_pow] at h_loc_18154
    simp only [map_sub, map_mul, map_pow]
    rw [h_loc_13579, e0, specialize_integer_variables, eval_weighted_homogenization_1 h_loc_22299 ξ hx, eval_weighted_homogenization_1 h_le_3292 ξ hx, eval_weighted_homogenization_1 h_loc_5257 ξ hx,
      eval_weighted_homogenization_1 h_loc_21173 ξ hx, eval_weighted_homogenization_1 h_loc_12647 ξ hx]
    set x := ξ (0, 0)
    have shifted_commutator_sandwich_eq_zero : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have mul_106 : (x ^ antilinear_part_eq) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← polynomial_data_16]
      ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * h_loc_18154 + (Δ.eval _ ^ p * bivariate_eval definable_chart_fiber_condition _ _) * shifted_commutator_sandwich_eq_zero -
      (bivariate_eval b _ _ ^ p * bivariate_eval qs _ _ * bivariate_eval (differentiate_coefficients G) _ _ ^ p) * mul_106 - (bivariate_eval G _ _ *
          bivariate_eval h2 _ _) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have h_loc_14264 : h_loc_15755 ^ p = transform_at_variable a antilinear_part_eq b ^ p * complex_vector_locus ^ p + eventually_zero_of_wronskian_eq_zero ^ p * transform_at_variable a (δ - a * N) hb1 ^
      p := by
    rw [show h_loc_15755 = transform_at_variable a antilinear_part_eq b * complex_vector_locus + eventually_zero_of_wronskian_eq_zero * transform_at_variable a (δ - a * N) hb1
        by linear_combination h_loc_5482,
      add_pow_char, mul_pow, mul_pow]
  have key : h_loc_15755 ^ p * (transform_at_variable a D q + transform_at_variable a (D - (a + 1) * p) qs * weighted_power_minor p a +
        transform_at_variable a (D - 2 * p) definable_chart_fiber_condition * polynomial_algebra_element p) =
      transform_at_variable a (p * δ + D) R + transform_at_variable a (p * δ + D - 2 * p) R' * polynomial_algebra_element p +
        eventually_zero_of_wronskian_eq_zero * (transform_at_variable a (p * δ + D - a * N) h1 + transform_at_variable a (p * δ + D - 2 * p - a * N) h2
            * polynomial_algebra_element p) +
        eventually_zero_of_wronskian_eq_zero ^ p * (transform_at_variable a (δ - a * N) hb1 ^ p * transform_at_variable a (D - (a + 1) * p) qs *
            weighted_power_minor p a -
          ((a * N : ℕ) : polynomial_algebra K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            transform_at_variable a antilinear_part_eq b ^ p * transform_at_variable a (D - (a + 1) * p) qs) +
        singleton_height_bound_iff * (x0 ^ p * transform_at_variable a antilinear_part_eq b ^ p * transform_at_variable a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + polynomial_algebra_element p * submodule_independence + (transform_at_variable a (D - (a + 1) * p) qs * weighted_power_minor p
        a) * h_loc_14264 -
      (transform_at_variable a antilinear_part_eq b ^ p * transform_at_variable a (D - (a + 1) * p) qs) * h_loc_11706
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : polynomial_algebra K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (exponent_table_1 a
        p) m →
        φ.IsWeightedHomogeneous (exponent_table_1 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : polynomial_algebra K) ^ n).IsWeightedHomogeneous (exponent_table_1 a p) (n *
            exponent_table_1 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (exponent_table_1 a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : polynomial_algebra K).IsWeightedHomogeneous (exponent_table_1 a p)
            (exponent_table_1 a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (exponent_table_1 a p)
    have h_mem_1968 : (MvPolynomial.C (a : K) : polynomial_algebra K) = (a : polynomial_algebra K) := map_natCast _ _
    have hS1 : (weighted_power_minor p a : polynomial_algebra K).IsWeightedHomogeneous (exponent_table_1 a p) (p + p *
        a) := by
      rw [weighted_power_minor, ← h_mem_1968]
      exact (wt (by simp [exponent_table_1, ternary_exponent]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [exponent_table_1, ternary_exponent]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (exponent_table_1 a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have pol_110 : (polynomial_algebra_element p : polynomial_algebra K).IsWeightedHomogeneous (exponent_table_1 a p) (2 * p) :=
        by
      rw [polynomial_algebra_element]
      exact (wt
          (by simp [exponent_table_1, ternary_exponent]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [exponent_table_1, ternary_exponent]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((polynomial_block_weighted_homogeneous p h_loc_5257).mul hS1)
    have spe_100 := wt (n := D) (by omega) ((polynomial_block_weighted_homogeneous p h_loc_22299).mul pol_110)
    exact ((polynomial_block_weighted_homogeneous p hq).add e2).add spe_100
  ·
    obtain ⟨A1, hA1⟩ := var_pow_dvd_block_data h_loc_22687.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := var_pow_dvd_block_data h_loc_22687.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub h_le_469]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), eventually_zero_of_wronskian_eq_zero, singleton_height_bound_iff} := Ideal.subset_span (by simp)
    have h_mem_992 : eventually_zero_of_wronskian_eq_zero ∈ Ideal.span {x0 ^ (D + k), eventually_zero_of_wronskian_eq_zero, singleton_height_bound_iff} := Ideal.subset_span (by simp)
    have h_mem_1867 : singleton_height_bound_iff ∈ Ideal.span {x0 ^ (D + k), eventually_zero_of_wronskian_eq_zero, singleton_height_bound_iff} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_mem_992))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_mem_992 p hp1))) (Ideal.mul_mem_right _ _ h_mem_1867)
  ·
    intro ξ h_arg_3979 h_arg_8118 hx _ h_loc_4634 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_arg_3979, h_arg_8118, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [eval_weighted_homogenization_1 h_mem_710 ξ hx, eval_weighted_homogenization_1 h_loc_21173 ξ hx] at hk'
    apply h_loc_4634
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have scaled_product_le_scaled_sq : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [scaled_product_le_scaled_sq] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * bivariate_eval R t0 s0 + bivariate_eval R' t0 s0 * MvPolynomial.eval ξ (polynomial_algebra_element p)) =
            0 := by
      linear_combination -hk'
    have abv_100 := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination abv_100

end ExplicitBounds_1.Curves_1

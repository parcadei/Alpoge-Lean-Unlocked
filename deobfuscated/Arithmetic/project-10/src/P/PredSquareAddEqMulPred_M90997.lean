import P.ExistsMonicDivisionDegreeBound_M68762

noncomputable section
namespace w_arith.D
open Polynomial

theorem pred_square_add_eq_mul_pred {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem canonical_transform_degree_identity {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ canonical_transform p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (canonical_transform p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + canonical_transform p a N := by
  zify [hN, hD]
  simp only [canonical_transform]
  push_cast
  ring

theorem canonical_transform_pred_degree_identity {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ canonical_transform p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + canonical_transform p a N) :
    p * (a * (N - 1) * (N - 1)) + (canonical_transform p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + canonical_transform p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [canonical_transform]
  push_cast
  ring

theorem weighted_specialization_homogeneous (h0 : number_field_polynomial_hypothesis_1)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (OrthogonalTripotentDecomposition F)[X]}, CommonFormallyEtaleHypersurfaceChart a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (exists_residue_specialization G H).IsHomogeneous (N * w)) : ideal_neighborhood_eval_nonvanishing := by
  intro p _ K _ _ _ a N chart_arithmetic_condition C0 b hL _ hA q qs definable_chart_fiber_condition R R' h_loc_4793 h_loc_22687 hq hqs hqt
  obtain ⟨α, β, lam, h_loc_18421⟩ := hL.data
  have complex_function_pairing := h_loc_18421.form
  have h_loc_19510 := hL.hom
  have hw1 := hL.tez_100
  obtain ⟨harnack_imaginary_part, hN2, hmonic, exists_weighted_homogeneous_monic_relation, hwG, -, -, h_arg_6453, hwb, h_arg_1608, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hmono, hdt, has_deriv_at_radial_eval, height_ratio_le, h_loc_13343, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_loc_14722 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_1123 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have dimension_eq : (a + 1) * p ≤ canonical_transform p a N := by
    simp only [canonical_transform]
    nlinarith
  have h_loc_7286 : 2 * p ≤ canonical_transform p a N := by
    simp only [canonical_transform]
    nlinarith
  have h_loc_17525 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have dimension_eq_1 := canonical_transform_degree_identity hN1 dimension_eq
  have h_le_469 : 2 * p ≤ p * (a * N * (N - 1)) + canonical_transform p a N := by omega
  have polynomial_data_16 := canonical_transform_pred_degree_identity hN1 h_loc_14722 dimension_eq h_le_469
  have submodule_norm_bounds := pred_square_add_eq_mul_pred (a := a) hN1
  simp only [bounded_ideal_neighborhood]
  unfold WeightedIrreducibilityBounds at h_loc_22687
  generalize h_loc_2815 : chart_arithmetic_condition.map (MvPolynomial.map (witt_constant_coeff_1 (p := p) (K := K))) = extended_automorphy_subgroup at *
  generalize hG : dehomogenize_ne_zero_of_is_homogeneous extended_automorphy_subgroup = G at *
  generalize hc : ternary_to_bivariate_1 C0 = c at *
  generalize hΔ : tripotent_polynomial_2 (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup)) = Δ at *
  generalize hD : canonical_transform p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_loc_19195 : a * (N - 1) * (N - 1) = antilinear_part_eq at *
  generalize hk : shifted_commutator_sandwich_eq_zero p N = k at *
  have h_le_656 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_loc_17525 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h_loc_17638 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → DifferentialHeightData a n u → DifferentialHeightData a m u := fun h hu => h ▸ hu
  have weight_add_degree_le : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → DifferentialHeightData a n u → DifferentialHeightData a m u := fun h hu => hmono _ _ _ h hu
  have h_loc_23562 : ∀ {n m : ℕ} {u v : K[X][X]}, DifferentialHeightData a n u → DifferentialHeightData a m v → DifferentialHeightData a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu wed_100 => h_loc_17638 (by push_cast; ring) (hmul _ _ _ _ hu wed_100)
  have h_loc_8468 : ∀ {n : ℕ} {u v : K[X][X]}, DifferentialHeightData a n u → DifferentialHeightData a n v → DifferentialHeightData a n (u - v) :=
    fun hu wed_100 => (log_height_add_le_of_finrank_le _ _ _ hu wed_100).2
  have h_loc_24498 : DifferentialHeightData a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_loc_15955 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), DifferentialHeightData a n u → DifferentialHeightData a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using h_loc_24498
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_loc_23562 ih hu
  have h_loc_5257 : DifferentialHeightData a ((D - (a + 1) * p : ℕ) : ℤ) qs := h_loc_17638 (by push_cast [Nat.cast_sub dimension_eq]; ring) hqs
  have h_loc_22299 : DifferentialHeightData a ((D - 2 * p : ℕ) : ℤ) definable_chart_fiber_condition := h_loc_17638 (by push_cast [Nat.cast_sub h_loc_7286]; ring) hqt
  have h_le_3292 : DifferentialHeightData a (antilinear_part_eq : ℕ) b := h_loc_17638 (by rw [← h_loc_19195]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have hle_103 : DifferentialHeightData a ((p * (a * N) : ℕ) : ℤ) c := h_loc_17638 (by push_cast; ring) hwc
  have h_le_4422 : DifferentialHeightData a ((a * N : ℕ) : ℤ) G := h_loc_17638 (by push_cast; ring) hwG
  have h_loc_11898 : DifferentialHeightData a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h_loc_17638 (by push_cast [Nat.cast_sub h_le_1123]; ring) (has_deriv_at_radial_eval _ _ h_le_4422)
  have h_loc_11085 : DifferentialHeightData a ((a * N - 1 : ℕ) : ℤ) (det_eq_vandermonde_sum G) :=
    h_loc_17638 (by push_cast [Nat.cast_sub h_loc_14722]; ring) (hdt _ _ h_le_4422)
  have h_ne_zero_5 : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h_arg_6453
    omega
  have h_mem_1866 : DifferentialHeightData a (δ : ℕ) (C Δ) := by
    have h' := (h_loc_13343 ((0 : ℕ) : ℤ) Δ 1 h_ne_zero_5).2 h_loc_24498
    rw [mul_one, h_arg_6453] at h'
    exact h_loc_17638 (by simp) h'
  have matrix_comparison_of_local_data : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have h_mem_710 : DifferentialHeightData a ((p * δ + D : ℕ) : ℤ) R := by
    refine weight_add_degree_le ?_ h_loc_22687.1
    push_cast
    linarith
  have h_loc_21173 : DifferentialHeightData a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine weight_add_degree_le ?_ h_loc_22687.2
    push_cast [Nat.cast_sub h_le_469]
    linarith
  obtain ⟨hb1, h_arg_829⟩ := h_arg_1608
  have h_loc_23430 : DifferentialHeightData a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : DifferentialHeightData a (δ : ℕ) (C Δ - b * derivative G) := h_loc_8468 h_mem_1866 (h_loc_17638 (by rw [submodule_norm_bounds]) (h_loc_23562 h_le_3292 h_loc_11898))
    have h' := (height_ratio_le N _ G _ hmonic exists_weighted_homogeneous_monic_relation hwG hnum).2
    rw [h_arg_829, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_loc_17638 (by push_cast [Nat.cast_sub h_loc_17525]; ring) h'
  obtain ⟨h1, h_le_3732⟩ := h_loc_4793.1
  have h_loc_3278 : DifferentialHeightData a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : DifferentialHeightData a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_loc_23562 (h_loc_15955 p h_mem_1866) hq
    have t2 : DifferentialHeightData a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      weight_add_degree_le (by rw [← dimension_eq_1]; push_cast; linarith) (h_loc_23562 (h_loc_23562 (h_loc_15955 p h_le_3292) hle_103) h_loc_5257)
    have h' := (height_ratio_le N _ G _ hmonic exists_weighted_homogeneous_monic_relation hwG (h_loc_8468 (h_loc_8468 t1 t2) h_mem_710)).2
    rw [h_le_3732, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_loc_17638 (by push_cast [Nat.cast_sub (le_trans h_le_656 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_loc_110⟩ := h_loc_4793.2
  have h_loc_12647 : DifferentialHeightData a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : DifferentialHeightData a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * definable_chart_fiber_condition) := by
      rw [C_pow]
      exact h_loc_17638 (by congr 1; omega) (h_loc_23562 (h_loc_15955 p h_mem_1866) h_loc_22299)
    have t2 : DifferentialHeightData a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * det_eq_vandermonde_sum G ^ p * qs) :=
      h_loc_17638 (by rw [← polynomial_data_16]; push_cast; ring) (h_loc_23562 (h_loc_23562 (h_loc_15955 p h_le_3292) (h_loc_15955 p h_loc_11085)) h_loc_5257)
    have h' := (height_ratio_le N _ G _ hmonic exists_weighted_homogeneous_monic_relation hwG (h_loc_8468 (h_loc_8468 t1 t2) h_loc_21173)).2
    rw [h_loc_110, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_loc_17638 (by push_cast [Nat.cast_sub h_le_656]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : weighted_homogeneous_coefficients a (a * N) extended_automorphy_subgroup := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [complex_function_pairing.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact complex_function_pairing.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [complex_function_pairing.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_loc_8536 := hCF.derivative_coeff_bound
  have h_loc_4357 := hCF.exists_monic_division_degree_bound
  have h_loc_12321 : (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup)).IsHomogeneous δ := by
    have h' := hres complex_function_pairing h_loc_8536.1 h_loc_8536.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h_le_1123, hN1]; ring] at h'
  have h_loc_25192 := trivariate_weighted_homogeneous hCF
  have polynomial_condition_6 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1 =
      ∑ j, block_matrix_eval K (MvPolynomial.pderiv j (to_trivariate_polynomial extended_automorphy_subgroup) ^ p) * MvPolynomial.X (j, 1) + block_matrix_eval K C0 := by
    rw [hw1, trivariate_map, h_loc_2815]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup)) =
        ξ (0, 0) ^ (a * N) * aeval_section_eq_inv_smul G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (block_matrix_eval K (MvPolynomial.pderiv 1 (to_trivariate_polynomial extended_automorphy_subgroup))) =
        ξ (0, 0) ^ (a * N - a) * aeval_section_eq_inv_smul (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (block_matrix_eval K (MvPolynomial.pderiv 2 (to_trivariate_polynomial extended_automorphy_subgroup))) =
        ξ (0, 0) ^ (a * N - 1) * aeval_section_eq_inv_smul (det_eq_vandermonde_sum G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (block_matrix_eval K C0) =
        ξ (0, 0) ^ (p * (a * N)) * aeval_section_eq_inv_smul c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_eq_pow_mul_dehomogenization hCF ξ hx, hG]
    · rw [trivariate_pderiv_middle, eval_eq_pow_mul_dehomogenization h_loc_8536 ξ hx, atlas_map_derivative, hG]
    · rw [trivariate_pderiv_last, eval_eq_pow_mul_dehomogenization h_loc_4357 ξ hx, atlas_map_coefficient_derivative, hG]
    · rw [eval_homogeneous_ternary_chart h_loc_19510 ξ hx, hc]
    · rw [eval_homogeneous_binary_chart h_loc_12321 ξ hx, hΔ]
  have h_loc_5482 : block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup))) -
      polynomial_block_data a antilinear_part_eq b * block_matrix_eval K (MvPolynomial.pderiv 1 (to_trivariate_polynomial extended_automorphy_subgroup)) = block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) * polynomial_block_data a (δ - a * N) hb1 := by
    apply ext_of_eval_ne_zero_coordinate ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, specialize_coefficients, -, -, h_loc_13579⟩ := ev ξ hx
    have h_loc_18154 := congrArg (fun u => aeval_section_eq_inv_smul u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_arg_829
    simp only [section_eval_sub, section_eval_mul, section_eval_constant] at h_loc_18154
    rw [map_sub, map_mul, map_mul, h_loc_13579, specialize_coefficients, e0, eval_weighted_homogenization_1 h_le_3292 ξ hx, eval_weighted_homogenization_1 h_loc_23430 ξ hx]
    have shifted_commutator_sandwich_eq_zero : ξ (0, 0) ^ antilinear_part_eq * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, submodule_norm_bounds]
    have mul_106 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' h_loc_17525]
    linear_combination ξ (0, 0) ^ δ * h_loc_18154 -
      (aeval_section_eq_inv_smul b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aeval_section_eq_inv_smul (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * shifted_commutator_sandwich_eq_zero -
      (aeval_section_eq_inv_smul G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aeval_section_eq_inv_smul hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * mul_106
  have hB1 : block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup))) ^ p * polynomial_block_data a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * polynomial_block_data a antilinear_part_eq b ^ p * polynomial_block_data a (D - (a + 1) * p) qs * block_matrix_eval K C0 -
      polynomial_block_data a (p * δ + D) R = block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) * polynomial_block_data a (p * δ + D - a * N) h1 := by
    apply ext_of_eval_ne_zero_coordinate ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, assemble_modular_levels, h_loc_13579⟩ := ev ξ hx
    have h_loc_18154 := congrArg (fun u => aeval_section_eq_inv_smul u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_le_3732
    simp only [section_eval_sub, section_eval_mul, section_evaluation_pow, section_eval_constant, Polynomial.eval_pow] at h_loc_18154
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_loc_13579, e0, assemble_modular_levels, eval_weighted_homogenization_1 hq ξ hx, eval_weighted_homogenization_1 h_le_3292 ξ hx, eval_weighted_homogenization_1 h_loc_5257 ξ hx, eval_weighted_homogenization_1 h_mem_710 ξ hx,
      eval_weighted_homogenization_1 h_loc_3278 ξ hx]
    have shifted_commutator_sandwich_eq_zero : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have mul_106 : ξ (0, 0) ^ p * (ξ (0, 0) ^ antilinear_part_eq) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← dimension_eq_1]
      ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * h_loc_18154 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * aeval_section_eq_inv_smul q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * shifted_commutator_sandwich_eq_zero -
      (aeval_section_eq_inv_smul b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        aeval_section_eq_inv_smul qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aeval_section_eq_inv_smul c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * mul_106 -
      (aeval_section_eq_inv_smul G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aeval_section_eq_inv_smul h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have submodule_independence : block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup))) ^ p * polynomial_block_data a (D - 2 * p) definable_chart_fiber_condition -
      polynomial_block_data a antilinear_part_eq b ^ p * polynomial_block_data a (D - (a + 1) * p) qs * block_matrix_eval K (MvPolynomial.pderiv 2 (to_trivariate_polynomial extended_automorphy_subgroup)) ^ p -
      polynomial_block_data a (p * δ + D - 2 * p) R' = block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) * polynomial_block_data a (p * δ + D - 2 * p - a * N) h2 := by
    apply ext_of_eval_ne_zero_coordinate ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, specialize_integer_variables, -, h_loc_13579⟩ := ev ξ hx
    have h_loc_18154 := congrArg (fun u => aeval_section_eq_inv_smul u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_loc_110
    simp only [section_eval_sub, section_eval_mul, section_evaluation_pow, section_eval_constant, Polynomial.eval_pow] at h_loc_18154
    simp only [map_sub, map_mul, map_pow]
    rw [h_loc_13579, e0, specialize_integer_variables, eval_weighted_homogenization_1 h_loc_22299 ξ hx, eval_weighted_homogenization_1 h_le_3292 ξ hx, eval_weighted_homogenization_1 h_loc_5257 ξ hx, eval_weighted_homogenization_1 h_loc_21173 ξ hx,
      eval_weighted_homogenization_1 h_loc_12647 ξ hx]
    have shifted_commutator_sandwich_eq_zero : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have mul_106 : (ξ (0, 0) ^ antilinear_part_eq) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← polynomial_data_16]
      ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * h_loc_18154 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * aeval_section_eq_inv_smul definable_chart_fiber_condition (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * shifted_commutator_sandwich_eq_zero -
      (aeval_section_eq_inv_smul b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        aeval_section_eq_inv_smul qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aeval_section_eq_inv_smul (det_eq_vandermonde_sum G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * mul_106 -
      (aeval_section_eq_inv_smul G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aeval_section_eq_inv_smul h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have h_loc_14264 : block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup))) ^ p = polynomial_block_data a antilinear_part_eq b ^ p * block_matrix_eval K (MvPolynomial.pderiv 1 (to_trivariate_polynomial extended_automorphy_subgroup)) ^ p + block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) ^ p * polynomial_block_data a (δ - a * N) hb1 ^ p := by
    rw [show block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup))) = polynomial_block_data a antilinear_part_eq b * block_matrix_eval K (MvPolynomial.pderiv 1 (to_trivariate_polynomial extended_automorphy_subgroup)) + block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) * polynomial_block_data a (δ - a * N) hb1 by linear_combination h_loc_5482, add_pow_char, mul_pow, mul_pow]
  have h_loc_11706 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1 - block_matrix_eval K (MvPolynomial.pderiv 1 (to_trivariate_polynomial extended_automorphy_subgroup)) ^ p * prime_power_block_data p a - block_matrix_eval K (MvPolynomial.pderiv 2 (to_trivariate_polynomial extended_automorphy_subgroup)) ^ p * adjoint_mem_and_neg_eigenvalue p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * block_matrix_eval K C0 =
      ((a * N : ℕ) : block_matrix_data K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) ^ p := by
    rw [polynomial_condition_6]
    exact block_matrix_derivative_identity C0 h_loc_25192
  have key : block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] (exists_residue_specialization extended_automorphy_subgroup (derivative extended_automorphy_subgroup))) ^ p * (polynomial_block_data a D q + polynomial_block_data a (D - (a + 1) * p) qs * prime_power_block_data p a + polynomial_block_data a (D - 2 * p) definable_chart_fiber_condition * adjoint_mem_and_neg_eigenvalue p) =
      polynomial_block_data a (p * δ + D) R + polynomial_block_data a (p * δ + D - 2 * p) R' * adjoint_mem_and_neg_eigenvalue p + block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) * (polynomial_block_data a (p * δ + D - a * N) h1 + polynomial_block_data a (p * δ + D - 2 * p - a * N) h2 * adjoint_mem_and_neg_eigenvalue p) +
      block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) ^ p * (polynomial_block_data a (δ - a * N) hb1 ^ p * polynomial_block_data a (D - (a + 1) * p) qs * prime_power_block_data p a - ((a * N : ℕ) : block_matrix_data K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * polynomial_block_data a antilinear_part_eq b ^ p * polynomial_block_data a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * polynomial_block_data a antilinear_part_eq b ^ p * polynomial_block_data a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + adjoint_mem_and_neg_eigenvalue p * submodule_independence + (polynomial_block_data a (D - (a + 1) * p) qs * prime_power_block_data p a) * h_loc_14264 - (polynomial_block_data a antilinear_part_eq b ^ p * polynomial_block_data a (D - (a + 1) * p) qs) * h_loc_11706
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : block_matrix_data K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (exponent_table a p) m →
        φ.IsWeightedHomogeneous (exponent_table a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : block_matrix_data K) ^ n).IsWeightedHomogeneous (exponent_table a p) (n * exponent_table a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (exponent_table a p) v).pow n
    have h_mem_1968 : (MvPolynomial.C (a : K) : block_matrix_data K) = (a : block_matrix_data K) := map_natCast _ _
    have hS1 : (prime_power_block_data p a : block_matrix_data K).IsWeightedHomogeneous (exponent_table a p) (p + p * a) := by
      rw [prime_power_block_data, ← h_mem_1968, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : block_matrix_data K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : block_matrix_data K)]
      exact (wt (by simp [exponent_table, analytic_tensor_entry]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [exponent_table, analytic_tensor_entry] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (exponent_table a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have pol_110 : (adjoint_mem_and_neg_eigenvalue p : block_matrix_data K).IsWeightedHomogeneous (exponent_table a p) (2 * p) := by
      rw [adjoint_mem_and_neg_eigenvalue, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : block_matrix_data K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : block_matrix_data K)]
      exact (wt (by simp [exponent_table, analytic_tensor_entry] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [exponent_table, analytic_tensor_entry] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((polynomial_block_weighted_homogeneous p h_loc_5257).mul hS1)
    have spe_100 := wt (n := D) (by omega) ((polynomial_block_weighted_homogeneous p h_loc_22299).mul pol_110)
    exact ((polynomial_block_weighted_homogeneous p hq).add e2).add spe_100
  ·
    obtain ⟨A1, hA1⟩ := var_pow_dvd_block_data h_loc_22687.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := var_pow_dvd_block_data h_loc_22687.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub h_le_469]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have h_mem_992 : block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_mem_1867 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), block_matrix_eval K (to_trivariate_polynomial extended_automorphy_subgroup), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (to_trivariate_polynomial chart_arithmetic_condition)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_mem_992))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_mem_992 p hp0))) (Ideal.mul_mem_right _ _ h_mem_1867)
  ·
    intro ξ h_arg_3979 h_arg_8118 hx _ h_loc_4634 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_arg_3979, h_arg_8118, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [eval_weighted_homogenization_1 h_mem_710 ξ hx, eval_weighted_homogenization_1 h_loc_21173 ξ hx] at hk'
    apply h_loc_4634
    have h_loc_24386 : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have scaled_product_le_scaled_sq : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [scaled_product_le_scaled_sq] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * aeval_section_eq_inv_smul R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        aeval_section_eq_inv_smul R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (adjoint_mem_and_neg_eigenvalue p)) = 0 := by
      linear_combination -hk'
    have abv_100 := (mul_eq_zero.mp h5).resolve_left h_loc_24386
    field_simp
    linear_combination abv_100

end w_arith.D

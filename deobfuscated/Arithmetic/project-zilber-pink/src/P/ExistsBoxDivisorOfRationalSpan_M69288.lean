import P.SumPowLePower_M11139

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.ColumnSpace
open Matrix is_admissible_matrix is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.MatrixSubmodule_2 SiegelGeometry

theorem exists_box_divisor_of_rational_span (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) (hA : is_admissible_matrix.complex_span_of_rational_vectors.number_field_polynomial_condition_47) : is_admissible_matrix.complex_span_of_rational_vectors.exists_dvd_of_box_dimension := by
  intro g r m
  obtain ⟨c, hc⟩ := hA (power_series_order_ideal g) (Fin r)
  refine ⟨(m * r + 3 + 2 + m) * c, fun τ hτ v ψ D X wed_100 hψ hE hR => ?_⟩
  have twisted_real_part_cosine_bound := fun b => weighted_matrix_eq_product_mul ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR twisted_real_part_cosine_bound
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : power_series_order_ideal g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, bracket_quadratic_form_le, map_zeta_ratio_inv_action, dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas, complex_submonoid, has_weierstrass_expansion⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = coordinate_block_matrix ψ D b i} (exists_nonzero_twisted_power_sum v) (fun i j => (wed_100 i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨evr_100, e, a, e0, e1, e2⟩ := hb
      have spe_100 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (abs_weighted_entry_le ψ D b i (fun p => by exact_mod_cast evr_100 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((coordinate_block_matrix ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [matrix_weighted_sum_formula, twisted_real_part_cosine_bound, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [exists_nonzero_twisted_power_sum, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (sum_pow_le_power _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, block_weight_coefficient ψ D b w i = 0 := fun w => (matrix_inv_and_det_derivative_formulas w).trans
    ⟨fun h b hb i => (matrix_weighted_sum_formula ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (matrix_weighted_sum_formula ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, bracket_quadratic_form_le.trans hb, fun i j => (map_zeta_ratio_inv_action i j).trans (by exact_mod_cast hb), finite_index_span_condition_mono dedekind_valuation_condition_1 hb, fun a ha w hw => ?_,
    (has_weierstrass_expansion ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (exists_affine_fourth_power_repr g).2.2.2.1 (Set.range fun l => exists_derivation_over_algebraic_extension (ψ l))
    have h3 := (h1 a).1 (((exists_affine_fourth_power_repr g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -complex_of_rooted_direction_system τ * toR (exists_derivation_over_algebraic_extension (ψ l)) = toR (exists_derivation_over_algebraic_extension (ψ l)) * -complex_of_rooted_direction_system τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [weighted_matrix_mul_right ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := complex_submonoid a ha
    have h2 : ∀ i j, (v + exists_positive_trace_ratio (projective_realization_bound q z)) i j = v i j + z i j / q := fun i j => by
      simp [exists_positive_trace_ratio, projective_realization_bound, div_eq_inv_mul]
    simp only [exists_nonzero_twisted_power_sum, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, is_compatible_lie_extension, n, hn⟩ := exists_common_positive_denominator_2 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := exists_common_positive_denominator_2 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (twisted_real_part_cosine_bound n i).symm.trans (matrix_sum_change_of_basis ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, block_weight_coefficient ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [block_weight_coefficient]
      | add _ _ _ _ p p' => rw [weighted_matrix_add_left, p, p', add_zero]
      | smul _ _ _ p => rw [matrix_smul_apply, p, mul_zero]
    have h3 := h2 _ hs
    rw [matrix_smul_apply, matrix_sum_change_of_basis ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne') (Nat.cast_ne_zero.2 P0))

end is_admissible_matrix.ColumnSpace

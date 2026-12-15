import P.PolynomialSizeBounds_M82975
import P.ContDiffAtSmulFderivApply_M72489
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace SmoothHypersurfaces_1
open IntegralExtensionTheory

theorem shafarevich_of_reduced_periods : substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → dedekind_extension_condition → homogeneous_polynomial_valuation_tests → dedekind_extension_property_6 → Med_100 → ideal_parameter_bound → shafarevich_finiteness_2 := by
  intro exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker tm integral_field_realization_norm_of_coords nonarchimedean_sum_le_one_mul pow_100 ms n d hd
  obtain ⟨c, hc⟩ := ms n d 1 hd
  obtain ⟨c₂, h₂⟩ := tm n d 1 (by omega)
  obtain ⟨c₃, h₃⟩ := nonarchimedean_sum_le_one_mul n d
  obtain ⟨c₄, h₄⟩ := pow_100 n
  refine ⟨c₃ * (c₂ * (c + 1) ^ c₂) * ((⌈c₄⌉₊ + 1) * d * (c₂ * (c + 1) ^ c₂)) ^ d, c * c₂ + (1 + c * c₂) * d, fun F D hF padic_field_derivation hD => ?_⟩
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators, -⟩ := exists_subst_hom_preserving_constant n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 padic_field_derivation) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    cont_diff_at_smul_fderiv_apply hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs padic_field_derivation
  have p1 := one_le_pow₀ (n := c) exists_symplectic_action_with_shift
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have H1 : 1 ≤ (c + 1) * |(D : ℝ)| ^ c := one_le_mul_of_one_le_of_one_le (by linarith) p1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, exi_122, inverse_matrix_relations, hE, t1, t2, matrix_submodule_bound_combined⟩ := h₂ ℚ _ _ (finrank_self ℚ).le H1 (mul_vec_eq_zero_of_det_ne_zero g.val d hQ) (det_102 g (cont_diff_at_smul_fderiv_apply hD (Int.cast_ne_zero.2 padic_field_derivation).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, fun ι => ((hg α).2 ι).trans (by linarith)⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 exi_122.ne') • g, rfl⟩
  rw [← determinant_product_equations_of_pos _ _ d hQ, ← hγ] at t1 t2 matrix_submodule_bound_combined
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using rel_index_eq_map_mul_ker.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) padic_field_derivation) (by omega)
  have exists_uniform_adjoint_residual_bound (O : ValuationSubring ℚ) := (integral_field_realization_norm_of_coords n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (integral_field_realization_norm_of_coords n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (integral_field_realization_norm_of_coords n d ℚ O _ (mul_vec_eq_zero_of_det_ne_zero γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_invertible_matrix_of_embeddings t0 fun i j => ⟨(io _).1 fun O => (exists_uniform_adjoint_residual_bound O i j).1, (io _).1 fun O => (exists_uniform_adjoint_residual_bound O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) bracket_quadratic_form_le
  obtain ⟨u, hu⟩ := definable_formula_exists_arrays c₄ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have curve_point_bound_of_auxiliary_bounds : (1 : ℝ) ≤ (⌈c₄⌉₊ + 1 : ℕ) := Nat.one_le_cast.2 (Nat.le_add_left 1 _)
  have k := (h₃ _ _ ((mul_vec_eq_zero_of_det_ne_zero γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 inverse_matrix_relations).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (matrix_submodule_bound_combined _).1
    (one_le_mul_of_one_le_of_one_le curve_point_bound_of_auxiliary_bounds T1) (fun i j => (hu i j).trans (mul_le_mul_of_nonneg_right ((Nat.le_ceil c₄).trans (Nat.cast_le.2 (Nat.le_succ _))) (abs_nonneg _))) α
  rw [← ((exists_subst_hom_preserving_constant n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((exists_subst_hom_preserving_constant n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  have := k.trans (exists_exponential_counting_parameters (h_loc_8047 := ⌈c₄⌉₊ + 1) (abs_nonneg _) (by positivity) hE (by rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast]))
  exact_mod_cast this
end SmoothHypersurfaces_1

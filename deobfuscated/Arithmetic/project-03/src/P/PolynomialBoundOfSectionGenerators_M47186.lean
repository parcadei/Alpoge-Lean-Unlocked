module
public import P.PowerWindowEndpointBound_M32131
public import P.LeJumpOfLeIterate_M54223
public import P.CoeffBivariateEquiv_M36390

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

private theorem bounded_extension_condition_2.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : bounded_extension_condition_2 F K n B) (hB : B ≤ B') : bounded_extension_condition_2 F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem ApproximateRootTranslations.BoundedSectionGenerators.polynomial_bound_of_section_generators {G : ℕ → ℕ} (hG : Num_100 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K} (he : X.BoundedSectionGenerators J e) :
    bounded_extension_condition_2 X.F X.K (8 * g - 8) ((jump_1^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := ApproximateRootTranslations.exists_related_labelled_polynomials (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have h_loc_9582 : 8 ≤ G^[2] b := hG.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)
  have h_le_2299 : 8 * g ≤ G^[3] b := hG.mat_101 h_loc_9582 (hG.hei_100 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.functional_sub_le_of_replacement h_le_2299
  have h4 : 4 ≤ G^[3] b := hG.exists_uniform_auxiliary_threshold (i := 1) (by norm_num)
  have h_le_4618 : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.pow_le_span_bounded_monomials hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.mat_101 (hG.up h_loc_9582 (by omega)) h_le_4618
  have number_field_polynomial_4 := ApproximateRootTranslations.labelled_polynomial_condition.power_window_endpoint_bound hG hg (hG.hei_100 5 hgb) (hG.hei_100 5 hd) hc he hE
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ i j, AbcStatement_1.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    field_size_le_iff.1 ((field_weight_filtration X.F J).exp_bound_of_scale_separation hG ((field_weight_filtration X.F J).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG number_field_polynomial_4 j) i)
  have projection_intertwines_matrix := bivariate_height_le_square_mul hE.coordinate_data_of_field_condition (hE.of_forall_coeff_eval hg) co_mul_vec_eq_map_of_real_mul_vec
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.step_succ_le_step hn
  have det_eq_weight_two_minor : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.pow_le_span_bounded_monomials hs (hG.exists_uniform_auxiliary_threshold (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.mat_101 (hG.up det_eq_weight_two_minor (by omega)) le_rfl
  have blo_104 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump_1^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump_1^[1] G b := hG.le_jump_of_le_iterate (by norm_num) hN
    exact hG.le_jump_iterate_of_le h1 (by norm_num)
  refine projection_intertwines_matrix.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast blo_104

end w_arith.scalar_extension_condition_1

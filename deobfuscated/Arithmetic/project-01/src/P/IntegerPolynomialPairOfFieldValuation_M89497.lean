import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsQuarticDuplicationMatrix_M37412

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.PolynomialGrowth (weighted_norm_bound)

theorem integer_polynomial_pair_of_field_valuation : ReductionAndAtlasHypotheses → square_corner_absolute_value_condition → exists_bounded_linear_change → exists_change_with_bounded_coefficients → integer_polynomial_pair_condition := by
  intro o transfer_definable_iff_from_distinguished_model integral_and_residue_independent ms s N n d a b r ha hb
  have combine_algebra_blocks := o.matrix_action_on_polynomial
  obtain ⟨c₁, h1⟩ := integral_and_residue_independent N r
  refine ⟨c₁, fun c₀ => ?_⟩
  obtain ⟨c₂, h2⟩ := ms s N n d a b c₀ ha
  obtain ⟨c₃, h3⟩ := transfer_definable_iff_from_distinguished_model s N n d a b r hb
  obtain ⟨c₄, h4⟩ := o.radial_contraction_of_theta_locus.2 s N d
  have self_adjoint_lie_projection_reindex : weighted_norm_bound fun X => X + (c₂ : ℝ) * X ^ c₂ := weighted_norm_bound.analytic_at_matrix_of.add ((weighted_norm_bound.const c₂).mul (weighted_norm_bound.analytic_at_matrix_of.pow c₂))
  have map_polynomial_coefficients_2 := (weighted_norm_bound.const c₃).mul (self_adjoint_lie_projection_reindex.pow c₃)
  obtain ⟨c, hc⟩ := ((weighted_norm_bound.const c₄).mul ((self_adjoint_lie_projection_reindex.add ((weighted_norm_bound.const c₁).mul ((map_polynomial_coefficients_2.mul weighted_norm_bound.analytic_at_matrix_of).pow c₁))).pow c₄)).add (map_polynomial_coefficients_2.pow ((s + 1) * d))
  refine ⟨c, ?_⟩
  intro K _ _ hr M F H hM H1 hF hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have exists_square_decomposition_of_quartic : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 K M F H hM H1 hF hG ge
  have k := (hc _ hH).2
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at exists_square_decomposition_of_quartic hH hg k ⊢
  have first_variable_not_mem_ideal := zero_le_one.trans hH
  have AnalyticPolynomials_1 : 1 ≤ X + (c₂ : ℝ) * X ^ c₂ := hH.trans (le_add_of_nonneg_right (by positivity))
  have hg' := fun α => NumberFieldValuation.mono (hg α) (le_add_of_nonneg_left first_variable_not_mem_ideal)
  beta_reduce at k
  generalize X + (c₂ : ℝ) * X ^ c₂ = Y at AnalyticPolynomials_1 hg' k
  have pol_105 := zero_le_one.trans AnalyticPolynomials_1
  obtain ⟨D, padic_field_derivation, Ana_100, io⟩ := h3 K M F g Y hr.le AnalyticPolynomials_1 hF hG hg'
  obtain ⟨γ, t, t0, t1, h_arg_3378, hγ⟩ := h1 K hr M D g padic_field_derivation io
  refine ⟨g * γ, t, t0, t1, h_arg_3378, fun α => ?_⟩
  have mu := ((combine_algebra_blocks s N K F).2.2.2.1 d hF.multiadditive_extension).1 g.val
  have q := (h4 K _ (Y + c₁ * (c₃ * Y ^ c₃ * X) ^ c₁) mu (AnalyticPolynomials_1.trans (le_add_of_nonneg_right (by positivity)))).1 ((D : K) • γ.val)
    (fun α => NumberFieldValuation.mono (hg' α) (le_add_of_nonneg_right (by positivity))) (fun i j => NumberFieldValuation.mono (hγ i j) (le_add_of_nonneg_of_le pol_105
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul Ana_100 exists_square_decomposition_of_quartic (abs_nonneg _) (by positivity)) _) c₁.cast_nonneg))) α
  rw [((combine_algebra_blocks s N K _).2.2.2.1 d mu).2.1, (combine_algebra_blocks s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  refine ⟨⟨_, pow_pos padic_field_derivation _, le_trans ?_ k, q.1⟩, fun ι => le_trans ?_ (((q.2 ι).trans (le_add_of_nonneg_right (by positivity))).trans k)⟩
  · rw [Nat.cast_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ D.cast_nonneg Ana_100 _)
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos padic_field_derivation _))

end ProjectiveVarieties_1

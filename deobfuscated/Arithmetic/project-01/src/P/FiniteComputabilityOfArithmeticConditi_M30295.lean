import P.InseparableResidueComparison_M45289
import P.ExistsQuarticDuplicationMatrix_M37412

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (arithmetic_point_condition Pol_100)
open SmoothHypersurfaces_1.EffectiveForm_1 (norm_sq_mul_pow_le_sum_of_squares)

theorem finite_computability_of_arithmetic_conditions : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_ideal_hypothesis_1 → dedekind_integrality_condition_18 → dedekind_field_condition_107 → finite_ball_dedekind_field_condition → ideal_factorization_condition → ideal_norm_condition_5 := by
  rintro o e cm ⟨h_arg_13656, scaled_product_le_scaled_sq, h4⟩ ⟨G₂, mul_106, h2⟩ ⟨G₃, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h3⟩ ⟨G₁, shifted_commutator_sandwich_eq_zero, h1⟩
  have combine_algebra_blocks := o.matrix_action_on_polynomial
  obtain ⟨g₁, connected_invariant_open_comparison, local_congruence_of_intertwining, le⟩ := cm G₁ shifted_commutator_sandwich_eq_zero
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.primitive_recursive _ _).2 a b).1
  have trace_ad_mul_ad_eq_dot_product : Computable fun σ => h_arg_13656 σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad scaled_product_le_scaled_sq connected_invariant_open_comparison) ad_mul_vec_eq_inclusion_mul_ad_mul_projection) mul_106) Computable.id) (Computable.const 2)
  refine ⟨G₁, shifted_commutator_sandwich_eq_zero, _, ((e.primitive_recursive _ _).2 trace_ad_mul_ad_eq_dot_product trace_ad_mul_ad_eq_dot_product).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have exists_square_decomposition_of_quartic : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at exists_square_decomposition_of_quartic hH hg ⊢
  have B := fun c c' k => e.log_exp_condition c c' _ (finrank ℚ K) k X X r1 hH
  have evr_100 : ∀ c, 1 ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have exi_122 : ∀ c, 0 ≤ norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) X := fun c => zero_le_one.trans (evr_100 c)
  have bounded_rename_monomial_mul_var : ∀ c c', c ≤ c' → norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) X ≤ norm_sq_mul_pow_le_sum_of_squares c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have eval_eq_zero_of_aeval_eq_zero_of_indep := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, padic_field_derivation, Ana_100, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (evr_100 _) hG hg
  obtain ⟨γ, t, t0, t1, h_arg_3378, hγ⟩ := h1 N N le_rfl K M D g padic_field_derivation io
  refine ⟨g * γ, t, t0, t1, h_arg_3378, fun α => ?_⟩
  have hF' := (((o.finite_field_condition_2 s N n d a b K F).1 hF).1 g).1
  replace Ana_100 := Ana_100.trans (eval_eq_zero_of_aeval_eq_zero_of_indep _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast padic_field_derivation
  have exi_119 := (mul_le_mul Ana_100 (exists_square_decomposition_of_quartic.trans (B 0 0 0).1) (abs_nonneg _) (exi_122 _)).trans (B _ 0 0).2.2.2.1
  have exists_affine_fourth_power_repr := ((e.log_exp_condition (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (local_congruence_of_intertwining (by omega))) le_rfl exi_119).trans (eval_eq_zero_of_aeval_eq_zero_of_indep _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (evr_100 _)).1 ((D : K) • γ.val) (fun α => NumberFieldValuation.mono (hg α) (bounded_rename_monomial_mul_var _ _ (by omega))) (fun i j => NumberFieldValuation.mono (hγ i j) exists_affine_fourth_power_repr) α
  replace q := NumberFieldValuation.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (exi_122 _) _) (exi_122 _)).trans (B _ _ 0).2.2.2.1)
  rw [((combine_algebra_blocks s N K _).2.2.2.1 d hF'.multiadditive_extension).2.1, (combine_algebra_blocks s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have power_growth_estimate_of_le_pow : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have polynomial_bound_by_sixth_power := power_growth_estimate_of_le_pow (h_arg_13656 σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos padic_field_derivation _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (bounded_rename_monomial_mul_var _ _ (le_trans (by omega) polynomial_bound_by_sixth_power)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg Ana_100 _).trans ((B _ 0 _).2.2.2.2.1.trans (bounded_rename_monomial_mul_var _ _ (le_trans (by omega) polynomial_bound_by_sixth_power)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos padic_field_derivation _))

end ProjectiveVarieties_1.E

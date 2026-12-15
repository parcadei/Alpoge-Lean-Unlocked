module
public import P.DifferentialExpression_M29544
public import P.ExceptionalMono_M04380

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem iterate_le_majorant {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_loc_21843, hj⟩ := blo_104
  obtain ⟨-, -, -, hmono, -, -, -, -, h_arg_9560, -⟩ := w_arith.V.EffectiveForm_1.polynomial_presentation_property G h_loc_21843
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump_1 G b' := h_arg_9560 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem valuation_extension_condition_satisfied : projective_height_bound_of_valuation_data := by
  intro G G' blo_104 hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind log_height_le_of_size_bound h_loc_16134 hq h_loc_23709 h_loc_84 hf h_loc_2086
  classical
  let X : projective_height_bound_of_valuation_data.witt_homogeneous_certificate r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.CubicSplittingHeightData g := ⟨hcard, hgen, hind, log_height_le_of_size_bound, h_loc_16134, hq, h_loc_23709, h_loc_84, hf, h_loc_2086⟩
  obtain ⟨h, hb, hW, noe_100⟩ := X.exists_prime_power_window_data blo_104.1 hT hX
  refine ⟨h, (w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ h h).1 (iterate_le_majorant blo_104 (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (noe_100 F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast iterate_le_majorant blo_104 (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast iterate_le_majorant blo_104 (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end Corollaries_1.LogCotangent_1

import P.IntegralMatrixWitness_M04338
import P.CoefficientComplexityLeTwiceHeight_M83428
import P.WittConditionOfPrimePowerWeights_M67174

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1

private theorem lift_linear_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (hG : SiegelGeneratorStep a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := hG
  have h_loc_14487 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_le_3110 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_loc_14487 b)
  have h_le_1518 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have exists_mvpolynomial_of_bivariate : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := exists_mvpolynomial_of_bivariate
    _ ≤ G g := h_loc_14487 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_le_1518
    _ ≤ G' g := exists_strip_exp_power g

theorem IntegralMatrixEstimates.integral_matrix_witness_number_field_polynomial : IntegralMatrixWitness ArithmeticPolynomials.number_field_polynomial_condition_14 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨PolynomialDifferential_3.variable_count 𝓜,
    (ArithmeticPolynomials.variable_count_le_six_mul_add_six hB).trans (lift_linear_lower_bound hG g),
    ArithmeticPolynomials.projective_ideal_witt_bound PolynomialDifferential_3.weighted_polynomial_condition_10 𝓜 I hH hC⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

import P.WeierstrassLevelStructure_M40062
import P.NumberFieldLogBound_M52806

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

section
variable {F : Type} [Field F] [NumberField F]

private theorem abc_height_nonneg (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem local_polynomial_height_nonneg (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : 0 ≤ local_polynomial_height G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ hP_1 P := fun P =>
    Finset.sum_nonneg fun _ _ => abc_height_nonneg _
  have hne_106 : 0 ≤ bivariate_coefficient_height G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold local_polynomial_height
  linarith [abc_height_nonneg α, abc_height_nonneg β, hP0 lam]

end

theorem integral_polynomial_condition_64 : number_field_integrality_condition_4 := by
  intro B hT hB a N d F _ _ _ G α β lam h_loc_5004 s t hs
  have h1 := hB a N F G α β lam h_loc_5004 s t hs
  have h2 := hT (B a N) F
  have h0 := local_polynomial_height_nonneg G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold local_polynomial_height at h1 h3
  linarith

end w_arith.AllDegreesForm_1

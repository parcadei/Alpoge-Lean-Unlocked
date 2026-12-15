import P.WeierstrassLevelStructure_M40062
import P.VojtaConjectureHolds_M69347

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial w_arith.D

variable {F : Type} [Field F] [NumberField F]

theorem one_le_logarithmic_field_height : 1 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := log_discriminant_nonneg_3 F
  unfold logarithmic_field_height
  nlinarith

theorem local_polynomial_height_nonneg (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) : 0 ≤ local_polynomial_height G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ AbcStatement_1.ht x := fun x => by
    unfold AbcStatement_1.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : OrthogonalTripotentDecomposition F, 0 ≤ hP_1 P := fun P => by
    unfold hP_1
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ bivariate_coefficient_height G := by
    unfold bivariate_coefficient_height
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold local_polynomial_height
  linarith [h₀ α, h₀ β, h₁ lam]

end w_arith.AllDegreesForm_1

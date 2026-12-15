import P.PairEqCodeOfEquality_M90806
import P.ComplexFamilyCondition_M01950

set_option autoImplicit false
namespace PolynomialMethods.J
open finite_scale_index
theorem monotone_subadditive_field_condition (S : DerivationEmbeddingInvariance) : MonotoneSubadditiveFunctional fun F => Z.number_field_matrix_condition_6 F S := fun F G l h D R s y k _ r a b => by
  obtain ⟨p, t, u, v⟩ := h D R s y k r a b
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k); linarith
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o (l R)) (le_of_mul_le_mul_left (by rwa [mul_zero]) (pow_pos (one_pos.trans_le o) (F R)) : 0 ≤ r + 1)
  exact ⟨p.trans e, t, u, fun i => ⟨(v i).1, (v i).2.1, fun σ => ((v i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩
end PolynomialMethods.J

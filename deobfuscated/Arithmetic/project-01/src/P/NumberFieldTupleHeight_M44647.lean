import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open MvPolynomial Height w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2
open Fintype (card)

namespace evaluation_log_height_sum

private lemma one_add_sum_log_height_le (γ : Type) [Fintype γ] (y : γ → ℚ) (J : ℝ)
    (hy : ∀ k, logHeight₁ (y k) ≤ 2 * J) (blo_104 : 1 ≤ J) :
    1 + ∑ k, logHeight₁ (y k) ≤ (1 + 2 * card γ) * J := by
  have hs : ∑ k, logHeight₁ (y k) ≤ ∑ _k : γ, 2 * J := Finset.sum_le_sum fun k _ => hy k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith

end evaluation_log_height_sum

open evaluation_log_height_sum in
theorem number_field_tuple_height : evaluation_log_height_sum := by
  intro hP γ _ N g A τ y J hτ hy blo_104 hN hA
  have h_loc_16021 : (0 : ℝ) ≤ J := le_trans zero_le_one blo_104
  have h_loc_5629 : ∀ l, logHeight₁ (aeval y (τ l)) ≤ (g * (1 + 2 * card γ) : ℝ) * J := fun l => by
    have h1 := hP γ g (τ l) y (hτ l)
    have h2 := one_add_sum_log_height_le γ y J hy blo_104
    calc logHeight₁ (aeval y (τ l)) ≤ g * (1 + ∑ k, logHeight₁ (y k)) := h1
      _ ≤ g * ((1 + 2 * card γ) * J) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg g)
      _ = (g * (1 + 2 * card γ) : ℝ) * J := by ring
  have hsum : ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
    calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ ∑ _l : Fin N, (g * (1 + 2 * card γ) : ℝ) * J :=
          Finset.sum_le_sum fun l _ => h_loc_5629 l
      _ = N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_mem_1609 : (N * (g * (1 + 2 * card γ)) : ℝ) ≤ A := by
    have : N * (g * (1 + 2 * card γ)) ≤ A :=
      le_trans (Nat.mul_le_mul_right _ hN) (by rw [← mul_assoc]; exact hA)
    exact_mod_cast this
  calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := hsum
    _ = (N * (g * (1 + 2 * card γ)) : ℝ) * J := by ring
    _ ≤ A * J := mul_le_mul_of_nonneg_right h_mem_1609 h_loc_16021

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth

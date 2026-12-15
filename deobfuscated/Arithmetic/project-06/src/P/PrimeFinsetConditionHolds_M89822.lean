import P.LocalPrimeConditionOfGluing_M54798

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101

theorem prime_finset_condition_holds_4 : prime_finset_condition_5 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound

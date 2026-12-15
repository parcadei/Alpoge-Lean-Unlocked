import P.Core_M92971
import P.AdActionEqCommutator_M48310
import P.ExistsUniformTraceBound_M64806
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace PolynomialExtensions_1
open exists_small_irreducible_factor_set_1
theorem exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 (K : ValuedFieldExtensions_6.translated_modular_norm) (a : K.F) : ad_action_eq_commutator a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← ValuedFieldExtensions_6.affine_height_embedding_1]
  exact congrArg ValuedFieldExtensions_6.affineHeight_1 (funext fun i => by fin_cases i <;> rfl)
theorem exists_small_irreducible_factor_set_1.height_mul_le_1 (a b : Alg_100) : ad_action_eq_commutator (a * b) ≤ ad_action_eq_commutator a + ad_action_eq_commutator b := by
  have k (K : ValuedFieldExtensions_6.translated_modular_norm) (a b : K.F) : ad_action_eq_commutator (a * b : K.F) ≤ ad_action_eq_commutator a + ad_action_eq_commutator b := by
    rw [exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1, exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1, exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field ![a, b] 0⟩ ⟨b, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field ![a, b] 1⟩
theorem exists_small_irreducible_factor_set_1.height_zpow_1 (a : Alg_100) (m : ℤ) : ad_action_eq_commutator (a ^ m) = m.natAbs * ad_action_eq_commutator a := by
  have p := exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 (.gen ![a])
  exact (p (⟨a, ValuedFieldExtensions_6.translated_modular_norm.coordinate_mem_generated_field ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end PolynomialExtensions_1

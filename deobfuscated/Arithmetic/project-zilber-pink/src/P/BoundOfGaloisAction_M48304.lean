module
public import P.DifferentialCoverTransform_M59972
public import P.IsTranscendenceBasisSumElim_M90161

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field

theorem EquivariantRadialContraction.bound_of_galois_action {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {extension_set_of_finset : ℝ} {m0 : ℕ}
    (hL : EquivariantRadialContraction h extension_set_of_finset m0) (τ : L ≃ₐ[ℚ] L) : ResidueRepresentativeBound (h.is_transcendence_basis_sum_elim τ) extension_set_of_finset := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.finite_conjugates_of_integral_tuple
      cover := hL.cover τ
      coeff_le_valuation_sum := fun a j => (hL.house τ a).1 j
      norm_embedding_le_mul_height_of_ne_zero := fun a => (hL.house τ a).2 }

end com_125.Field

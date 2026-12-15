module
public import P.GaloisScaleData_M64671

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_automorphism_le (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) ≤ NumberField.house x := by
  unfold NumberField.house
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at]
  exact NumberField.norm_embedding_le_house x (φ.comp τ.toRingEquiv.toRingHom)

theorem house_automorphism (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) = NumberField.house x := by
  refine le_antisymm (house_automorphism_le τ x) ?_
  simpa using house_automorphism_le τ.symm (τ x)

theorem house_galois_smul (τ : L ≃ₐ[ℚ] L) (u : 𝓞 L) :
    NumberField.house (((τ • u : 𝓞 L)) : L) = NumberField.house (u : L) := by
  have h : (((τ • u : 𝓞 L)) : L) = τ (u : L) := rfl
  rw [h, house_automorphism]

end com_125.Field.Quantitative_1.GaloisDistributions

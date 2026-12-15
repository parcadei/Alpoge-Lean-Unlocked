module
public import P.EmbeddingFamilyDescent_M85910
public import P.MapScalarMatrixLe_M27444
public import P.ExistsNonzeroCoeffExpansion_M51051
public import P.MapBlockDiagonalProduct_M17221

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field.ContinuousGaloisActions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem galois_sum_mass (S T : h.W.M.Sub Unit) :
    Fin_101.eta_100 ((h.e Unit S).sum_bilinear_columns_mul_transpose (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, Fin_101.eta_100 (S ⊓ h.exists_independent_descent σ Unit T) := by
  classical
  have is_unit_of_matrix_base_change : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [int_102.Sub.map, arithmetic_action_mul_1, Submodule.map_comp]
  have bounded_field_representation_one : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [int_102.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).sum_bilinear_columns_mul_transpose (h.e Unit T)).map (GaloisExtension.exists_aeval_compatible_specialization h.b) =
      int_102.Sub.wei_100 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.exists_independent_descent σ Unit T) := by
    refine le_antisymm (GaloisExtension.descent_measure_eq_sum h S T) ?_
    calc (int_102.Sub.wei_100 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.exists_independent_descent σ Unit T))
        = ((int_102.Sub.wei_100 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.exists_independent_descent σ Unit T)).map
            (GaloisExtension.galois_basis_matrix h.b)).map (GaloisExtension.exists_aeval_compatible_specialization h.b) := by
          rw [is_unit_of_matrix_base_change, GaloisExtension.basis_matrix_mul_inverse_1, bounded_field_representation_one]
      _ ≤ _ := hmono _ (GaloisExtension.inf_descent_family h S T)
  rw [← ProjectiveMatrix.ratio_multiplier_map_invariant (GaloisExtension.basis_matrix_mul_inverse h.b) ((h.e Unit S).sum_bilinear_columns_mul_transpose (h.e Unit T)), heq,
    Fin_101.product_dimension_eq_sum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.rank_map_eq_card_mul _

end com_125.Field.ContinuousGaloisActions

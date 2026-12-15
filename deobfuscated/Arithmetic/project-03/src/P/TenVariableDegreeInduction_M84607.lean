module

public import P.ExistsComplementaryRankMinor_M31575
public import P.LatticeProductComparison_M19394
import P.ExistsBoundAfterMatrixMap_M56427

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem GeneratedSublattice.exists_invertible_matrix_of_composition {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : GeneratedSublattice 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.wei_100 U ⊓ Sub.exi_108 k ⊥).map p := (MatrixSubspace_1.related_images_of_generated_sublattice h).fin
end int_102
theorem int_102.Hom.ten_variable_degree_induction {R : Type} [CommRing R] {M N P : int_102.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.app_sup, hχ, hχ, hχ, ψ.app_sup]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.app_inf, hχ, hχ, hχ, ψ.app_inf]
  · change χ ι _ = _
    rw [← φ.app_top, hχ, ψ.app_top]
  · change χ ι _ = _
    rw [← φ.app_bot, hχ, ψ.app_bot]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.map_polynomial_action, hχ, hχ, ψ.map_polynomial_action]
  · change χ _ _ = (χ _ _).exi_108 t
    rw [← φ.matrix_identity_2, hχ, hχ, ψ.matrix_identity_2]

end Ari_102

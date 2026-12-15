module
public import P.FieldOfSelectedSeries_M30960

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem map_selected_series_one (definable_exists_of_reindexing : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (definable_exists_of_reindexing o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing) :
    ψ ⟨w (definable_exists_of_reindexing o), formal_series_relation_apply (definable_exists_of_reindexing o)⟩ = 1 := by
  rw [show (⟨w (definable_exists_of_reindexing o), formal_series_relation_apply (definable_exists_of_reindexing o)⟩ : series_subalgebra x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem adjoin_selected_series_image (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (hψ : ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (field_tuple F d) (Φ (w (definable_exists_of_reindexing l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (field_of_selected_series Φ w definable_exists_of_reindexing)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem aeval_relation_map_selected_series (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (h_loc_345 : ∀ i, aeval (fun l => w (definable_exists_of_reindexing l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing) (i : h_arg_4678) :
    aeval (fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → series_subalgebra x w := fun l => ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩
  have com_102 : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have wed_100 := MvPolynomial.comp_aeval_apply (R := k) p
      ((series_subalgebra x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at wed_100
    rw [wed_100]
    exact h_loc_345 i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (field_of_selected_series Φ w definable_exists_of_reindexing) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have h_loc_3755 := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [com_102, map_zero] at h_loc_3755
  exact h_loc_3755.symm

end Corollaries_1.GeneratedCotangent_1

module
public import P.ReindexCoordinateFamily_M63944
public import P.ExtendResidueCoordinatesVal_M98836

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_11
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.AdelicVolumes

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cast_coordinate_family_apply {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (characteristic_locus → mem_of_coordinate_extension D a) = (characteristic_locus → mem_of_coordinate_extension D b))
    (f : characteristic_locus → mem_of_coordinate_extension D a) (o : characteristic_locus) : cast h f o = cast (congrArg (mem_of_coordinate_extension D) hab) (f o) := by
  subst hab; rfl

def split_coordinate_equiv_1 {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, mem_of_coordinate_extension D (selected_exponent S N N' α)) ≃ ((a : {α // α ∈ S}) → mem_of_coordinate_extension D (N' a)) × ((a : {α // α ∉ S}) → mem_of_coordinate_extension D (N a)) where
  toFun f := (fun a => cast (by simp [selected_exponent, a.2]) (f a), fun a => cast (by simp [selected_exponent, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [selected_exponent, h]) (p.1 ⟨α, h⟩) else cast (by simp [selected_exponent, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem combine_coordinates_eq_inverse (w : FlatUltrafilterModel L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α)) :
    (fun o α => select_coordinate_families_on_finset w S Y Y' α o) =
      fun o => (split_coordinate_equiv_1 S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [select_coordinate_families_on_finset, h, dif_pos, split_coordinate_equiv_1, Equiv.coe_fn_symm_mk]
    exact cast_coordinate_family_apply (by simp [selected_exponent, h]) _ _ _
  · simp only [select_coordinate_families_on_finset, h, dif_neg, not_false_eq_true, split_coordinate_equiv_1, Equiv.coe_fn_symm_mk]
    exact cast_coordinate_family_apply (by simp [selected_exponent, h]) _ _ _

theorem restricted_coordinates_observable (w : FlatUltrafilterModel L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : characteristic_locus → Θ)
    (h : siegel_uniformization_1 (exi_114 (exi_114 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    siegel_uniformization_1 (exi_114 (fun o α => select_coordinate_families_on_finset w S Y Y' α o) V) := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h ((split_coordinate_equiv_1 S N N').symm.prodCongr (Equiv.refl Θ))
  rw [combine_coordinates_eq_inverse w S Y Y']
  exact h'

theorem uniformization_restrict_coordinates (w : FlatUltrafilterModel L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (Y' : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N' α))
    (h : siegel_uniformization_1 (exi_114 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    siegel_uniformization_1 (fun o α => select_coordinate_families_on_finset w S Y Y' α o) := by
  have h' := FiniteMeasureModels.siegel_uniformization_comp_equiv h (split_coordinate_equiv_1 S N N').symm
  rw [combine_coordinates_eq_inverse w S Y Y']
  exact h'

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_11

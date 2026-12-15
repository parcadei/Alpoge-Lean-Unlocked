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

theorem uniform_comp_injective {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension D (Alg_100 γ)) (h : siegel_uniformization_1 (fun o γ => X γ o)) : siegel_uniformization_1 (fun o α => X (pos α) o) := by
  let f : (∀ γ, mem_of_coordinate_extension D (Alg_100 γ)) →+ (∀ α, mem_of_coordinate_extension D (Alg_100 (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => mem_of_coordinate_extension D (Alg_100 γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => mem_of_coordinate_extension D (Alg_100 γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => mem_of_coordinate_extension D (Alg_100 γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact siegel_uniformization_1.comp h (prime_condition_of_surjective f hf)

end com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_11

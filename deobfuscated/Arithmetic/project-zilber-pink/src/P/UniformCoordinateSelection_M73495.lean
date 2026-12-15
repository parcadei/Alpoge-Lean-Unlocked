module
public import P.ExtendCoordinateFamily_M91243
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IterateSatisfiesMask_M21605
public import P.CharacteristicFamilyPostcomp_M47067
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PrimeIdealMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_coordinate_selection (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ}
    [∀ γ, NeZero (Alg_100 γ)] (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (hX : siegel_uniformization_1 fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    satisfies_masked_bounds w.toMaskedCoefficientBounds (exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (X (pos α))) s) := by
  classical
  let r : (∀ γ, mem_of_coordinate_extension w.D (Alg_100 γ)) →+ (∀ α : κ, mem_of_coordinate_extension w.D (Alg_100 (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : mem_of_coordinate_extension w.D (Alg_100 (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : siegel_uniformization_1 fun o (α : κ) => X (pos α) o := hX.comp (prime_condition_of_surjective r hr)
  have hI : joint_observable_condition fun α => X (pos α) := (joint_iff_marginals_and_independence.mp hU).2
  have hC : joint_observable_condition fun α => residue_coordinates p (X (pos α)) :=
    characteristic_family_postcomp hI (fun _ x => p.1.ι (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x))
  exact iterate_satisfies_mask (h := w.toMaskedCoefficientBounds) _ hC s

end com_125.Field.Quantitative_1.subspace_bound_condition.PrimeIdealMeasure

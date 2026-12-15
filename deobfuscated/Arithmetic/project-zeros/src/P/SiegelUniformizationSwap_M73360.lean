module

public import P.SmallRangeSequence_M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_swap_1 (w : FlatUltrafilterModel L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : characteristic_locus → mem_of_coordinate_extension w.D q') (h_loc_24608 : κ → characteristic_locus → mem_of_coordinate_extension w.D q) (hU : siegel_uniformization_1 (exi_114 X fun o k => h_loc_24608 k o)) :
    siegel_uniformization_1 (exi_114 X fun o k => w.galois_translate 1 (h_loc_24608 k) (fun o' => -w.conjugate_integer_family 1 X o') o) := by
  classical
  let s : mem_of_coordinate_extension w.D q' → mem_of_coordinate_extension w.D q := fun x => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) q (-exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x)
  let e : mem_of_coordinate_extension w.D q' × (κ → mem_of_coordinate_extension w.D q) ≃ mem_of_coordinate_extension w.D q' × (κ → mem_of_coordinate_extension w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence

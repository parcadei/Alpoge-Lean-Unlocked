module
public import P.ExtendCoordinateFamily_M91243
public import P.ExistsQuotientProductEquiv_M08145

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalDensity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indep_residue_coordinate_sub (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {Y : characteristic_locus → mem_of_coordinate_extension w.D q'} (hXY : siegel_uniformization_1 (exi_114 X Y)) (hP : place_index p ∣ q') :
    Indep (fun o => residue_coordinates p X o - residue_coordinates p Y o) X := by
  obtain ⟨R, _, e, he⟩ := com_125.Field.PrimeIdeals.exists_quotient_product_equiv (w.is_transcendence_basis_sum_elim 1) p.1.ι hP
  obtain ⟨_, hY, h_loc_10636⟩ := uniform_pair_iff.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have h_loc_17103 : siegel_uniformization_1 fun o => e (Y o) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hY e
  obtain ⟨hC, -, -⟩ := uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from h_loc_17103)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    h_loc_10636.symm.mono (fun ω ω' h => by simp only [h]) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl X)
  have hS := (Indep.finite_polynomial_system_estimate hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, residue_coordinates p X o - residue_coordinates p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, residue_coordinates, FlatUltrafilterModel.conjugate_integer_family]
  rw [key ω, key ω', h]

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalDensity

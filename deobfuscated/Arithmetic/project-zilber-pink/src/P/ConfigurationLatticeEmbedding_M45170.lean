module
public import P.EmbeddingFamilyDescent_M85910

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field.ContinuousGaloisActions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem configuration_lattice_embedding (I : Finset prime_measure_index) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) κ S) :
    int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.step_eq_ext x a hx, h.ext_of_sum_coordinates]
    exact int_102.GeneratedSublattice.wei_100 fun _ => int_102.GeneratedSublattice.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ h_arg_9163 h_arg_14040 => rw [map_inf]; exact int_102.GeneratedSublattice.inf h_arg_9163 h_arg_14040
  | sup _ _ h_arg_9163 h_arg_14040 => rw [map_sup]; exact int_102.GeneratedSublattice.sup h_arg_9163 h_arg_14040
  | map t _ ih => rw [h.e_map]; exact int_102.GeneratedSublattice.map _ ih
  | comap t _ ih => rw [h.matrix_subspace_compatibility]; exact int_102.GeneratedSublattice.comap _ ih

end com_125.Field.ContinuousGaloisActions

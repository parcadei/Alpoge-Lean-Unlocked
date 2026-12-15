module
public import P.PadicComplexValuation_M73159
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsCommonExceptionalInteger_M40893

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.type_a_weight_parity_condition.parameter_condition_of_loc {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) : is_admissible_point y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset prime_measure_index, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact eventual_residue_model_bound (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, residue_model_supported_on_variables fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact Fin_101.subspace_divisor_of_le (residue_model_set_mono (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (Fin_101.generated_sublattice_mem_divisor_data_1 (hf _ hm))

end com_125.Field

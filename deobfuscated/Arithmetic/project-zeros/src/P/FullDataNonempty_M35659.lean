module

public import P.ExistsUniformTraceBound_M30154
public import P.NormBoundAddPerturbation_M81179

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem ConfigurationMeasureData.full_data_nonempty (P : ConfigurationMeasureData) : Nonempty Full_1 := by
  obtain ⟨W, hW, local_derivation_defect_le⟩ := matrix_conditions_of_compatibility
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_prime_measure_sequence W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.is_model_iff_integral_projective_family h hW).differential_cover_transform eventual_residue_model_closure
  obtain ⟨h_loc_4494, h_loc_20909⟩ := local_derivation_defect_le P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.is_model_iff_integral_projective_family h hW, r, gen, hl.witt_filtration_finset_prod h hW r, hl.add h hW r, hl.lift h hW r,
    hl.dist_lift_eq h hW r⟩, hl.exists_invertible_matrix_of_composition h hW r, h_loc_4494, h_loc_20909⟩⟩
end Ari_102

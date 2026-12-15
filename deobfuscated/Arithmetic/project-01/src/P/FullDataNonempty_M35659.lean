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
  obtain ⟨W, hW, pow⟩ := matrix_conditions_of_compatibility
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_prime_measure_sequence W (hyperfilter ℕ)
  have h := hl.is_model_iff_integral_projective_family h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.differential_cover_transform eventual_residue_model_closure
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.witt_filtration_finset_prod h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.dist_lift_eq h𝒰 hW r⟩,
    hl.exists_invertible_matrix_of_composition h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end Ari_102

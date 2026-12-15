module

public import P.WittFiltrationFinsetProd_M01402

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem NormalizedMeasureModel.configuration_measure_data_nonempty (m : NormalizedMeasureModel prime_measure_index) : Nonempty ConfigurationMeasureData :=
  let ⟨J, Δ, blo_104, h⟩ := m.exists_integral_projective_family_1
  let ⟨M, F, r, gen⟩ := h.differential_cover_transform eventual_residue_model_closure
  ⟨⟨J, Δ, M, F, h, r, gen, blo_104.witt_filtration_finset_prod h r, blo_104.add h r, blo_104.lift h r, blo_104.dist_lift_eq h r⟩⟩

end Ari_102

import P.ExistsUniformTraceBound_M06476
import P.SubmoduleTopologyProperty_M42673
import P.RingMapCompCompatible_M60010

namespace is_dependent_over_set

open NumberField int_106 PairedCoreHypotheses
variable {K : Equ_100} [NumberField K]

theorem encard_ge_of_short_vector : nsmul_surjective_and_card_ker_1 := by
  exact natural_bound_of_dedekind_and_topology dedekind_field_geometry submodule_topology_property

end is_dependent_over_set

import P.ExistsSectionDerivativeMatrix_M15157
import P.AnalyticLocalSection_M34617

namespace PairedCoreHypotheses

open int_106 Filter Topology CategoryTheory AlgebraicGeometry Limits EffectiveFaltings_1 GeometricLimits Matrix TensorProduct AnalyticGeometry
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem dedekind_field_geometry : local_section_number_field_place_condition := fun _ X => by
  obtain ⟨C⟩ := nonempty_split_invariant_frame X
  exact ⟨⟨C.U, C.s, fun σ => (C.exists_uniformization_lattice σ).imp fun _ h => h.1⟩⟩

theorem submodule_topology_property : local_section_dedekind_factorization_condition := fun _ _ _ _ _ _ h => (AnalyticGeometry.prime_specialization_of_uniformizer h).1

end PairedCoreHypotheses

module

public import P.DenseRationalPlaceSystem_M32461
public import P.Core_M98024
import P.Measure_Poly_M35400

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem DenseRationalPlaceSystem.generated_sublattice_comparison_1 (A : DenseRationalPlaceSystem) {k} (E E' E'' : weighted_atlas_transform.Data_1 A.M k) (I I' : Finset prime_measure_index)
    (hI : Disjoint I I')
    (h : ∀ v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v)
    (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).exi_113 p = (E.h A.mass).exi_113 p ⊞₂ (E'.h A.mass).exi_113 p := by
  exact weighted_atlas_transform.add (fun S T hS hT => A.prod.alg_100 hI S hS T hT) E E' E'' h h' hg hz p hp
end Ari_102

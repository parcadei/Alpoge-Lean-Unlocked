module

public import P.Core_M34333
public import P.PrimePowPos_M23016

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

open Classical in
structure CompatibleProjectiveFiltrations (L : OnePoint K → BoundedLieFiltration M) : Prop where
  adj_100 : ∀ s s', s ≠ s' → Mri_100.compatible_ring_filtrations (L (exists_intermediate_field_with_indep_generators p s)) (L (exists_intermediate_field_with_indep_generators p s'))
  place_outside : ∀ s, finite_point_modification p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L
    (exists_intermediate_field_with_indep_generators p s) = L (exists_intermediate_field_with_indep_generators p s)
def filtration_family_condition (L : OnePoint K → BoundedLieFiltration M) (y : BoundedLieFiltration M) : Prop :=
  Mri_100.weighted_witt_matrix_condition (L (0 : K)) (L (1 : K)) y ∧ Mri_100.weighted_witt_matrix_condition (L (0 : K)) (L OnePoint.infty) y ∧
    Mri_100.weighted_witt_matrix_condition (L (1 : K)) (L OnePoint.infty) y
def one_point_filtration_condition (L : OnePoint K → BoundedLieFiltration M) : Prop := ∀ s a, (L (exists_intermediate_field_with_indep_generators p s)).exists_computable_theta_level {a} = 0
end Ari_102.PrimeLocalAnalysis

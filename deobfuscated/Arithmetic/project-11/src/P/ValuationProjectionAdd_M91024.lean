import P.DistNormalizeLeOfZero_M88122
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878

namespace ExplicitBounds_1.Foundations
open Ari_102 MetricCone

theorem valuation_projection_add_1 {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left,
    MetricCone.binary_sum_comm, Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

end ExplicitBounds_1.Foundations

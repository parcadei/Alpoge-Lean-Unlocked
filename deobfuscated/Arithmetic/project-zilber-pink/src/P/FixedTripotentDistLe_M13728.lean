module

public import P.FlatUltrafilterModel_M04735
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Had_100

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem fixed_tripotent_dist_le (z z' : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent z') ≤ dist z z' :=
  (v.filtration_projection_properties z z').1.trans (Mri_100.dist_normalize_le_of_zero v.pairing_singleton_eq_integral z z')

theorem filtration_coeff_zero (n : v.T.toCommensurableSublatticeFamily.X) : v.b (0 : Mri_100 𝔏) n = 0 := by
  have h := v.abs_coordinate_le_mul_dist 0 n
  have hn : isi_100 (0 : Mri_100 𝔏).exists_maximal_ideal_of_valuation = 0 :=
    le_antisymm ((Mri_100.size_le_of_bounded_filtration v.pairing_singleton_eq_integral 0).trans (by simp)) (by unfold MetricCone.isi_100; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end com_125

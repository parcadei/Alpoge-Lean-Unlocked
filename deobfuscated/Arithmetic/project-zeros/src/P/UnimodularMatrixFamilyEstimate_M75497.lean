module

public import P.ExistsBoundAfterMatrixMap_M59365
import P.DataReindexShift_M26028

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixMeasure_8

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem unimodular_matrix_family_estimate {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) (g : residue_coordinate_space)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hgy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => g • y v) R hgy).exi_107.exi_113 p = g • (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).exi_107.exi_113 p := by
  exact weighted_atlas_transform.finite_rank_multiplier_criterion (w.A.act.hom g) (w.A.ratio_multiplier_eq g Unit) (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy)
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end ExtendedRiemannHypothesis_1.MatrixMeasure_8

module

public import P.FiltrationLevelOfBoundedIntegral_M13752
public import P.DisjointAverageNormDistBounds_M28661
public import P.BoundedParameterSetOfLoc_M68071
public import P.DataReindexShift_M26028
public import P.ExistsLimitPolynomialSystem_M65294
public import P.WeightedSumOnCountFibre_M95182

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.ArithmeticMatrixMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem separated_matrix_family_estimate {A : DenseRationalPlaceSystem} {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : residue_coordinate_space) (p : ℚ × ℚ) :
    g • ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (x v)) R fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _).exi_107.exi_113 p).exists_maximal_ideal_of_valuation =
      ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (g • x v)) R fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _).exi_107.exi_113 p).exists_maximal_ideal_of_valuation := by
  have hz : ∀ v, (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (g • x v)) R fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _).z v =
      Fin_101.map_mem_cone_of_maps_generators (A.act.hom g) (A.ratio_multiplier_eq g Unit)
        ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (x v)) R fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _).z v) := fun v => by
    show weighted_atlas_transform.filtration_eq_self_of_bounded R (g • x v) = Fin_101.map_mem_cone_of_maps_generators (A.act.hom g) (A.ratio_multiplier_eq g Unit) (weighted_atlas_transform.filtration_eq_self_of_bounded R (x v))
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]
    exact (PolynomialMeasure.finite_rank_measure_comparison_1 (A.act.hom g) (A.ratio_multiplier_eq g Unit) R (x v)).symm
  rw [weighted_atlas_transform.finite_rank_multiplier_criterion (A.act.hom g) (A.ratio_multiplier_eq g Unit)
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (x v)) R fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _)
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => weighted_atlas_transform.filtration_eq_self_of_bounded R (g • x v)) R fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _) rfl hz p,
    NormalizedMeasureAction.smul_eq_left_mul_matrix, ← coprime_power_twist_height_bound.action_preserves_valuation_ideal]
  rfl

end ExtendedRiemannHypothesis_1.FiniteIndexData.ArithmeticMatrixMeasure

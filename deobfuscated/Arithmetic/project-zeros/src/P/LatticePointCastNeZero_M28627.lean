module

public import P.SquareCornerBounds_M08298
public import P.DistNormalizeLeOfZero_M88122
public import P.EstimateAddLimitLeTranslate_M74262
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ScaledIndexMaps

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem lattice_point_cast_ne_zero {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : lattice_point_condition ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem invariant_tuple_estimate {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt exists_specialization_aeval_ne_zero : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (h_loc_14615 : lattice_point_condition ν exists_specialization_aeval_ne_zero)
    (t : ℝ≥0) (R : ℕ) (z : Fin k → Inv_100 w Γ) (X : characteristic_locus → Γ) :
    isi_100 ((wei_102 hν t R z X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation =
      isi_100 ((wei_102 hν t R z X).exi_107.exi_113 ((exists_specialization_aeval_ne_zero.1 : ℚ), (exists_specialization_aeval_ne_zero.2 : ℚ))).exists_maximal_ideal_of_valuation := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  set D := wei_102 hν t R z X
  have s1 := Mri_100.centered_norm_sq hm (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := Mri_100.centered_norm_sq hm (D.exi_107.exi_113 ((exists_specialization_aeval_ne_zero.1 : ℚ), (exists_specialization_aeval_ne_zero.2 : ℚ)))
  rw [← weighted_atlas_transform.FixedPairDecomposition.invariant_eq_square _ (lattice_point_cast_ne_zero exists_ad_nilpotent_eigenvector_of_row_pairings), weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 D (lattice_point_cast_ne_zero exists_ad_nilpotent_eigenvector_of_row_pairings)] at s1
  rw [← weighted_atlas_transform.FixedPairDecomposition.invariant_eq_square _ (lattice_point_cast_ne_zero h_loc_14615), weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 D (lattice_point_cast_ne_zero h_loc_14615)] at s2
  have hsq : isi_100 (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation ^ 2 =
      isi_100 (D.exi_107.exi_113 ((exists_specialization_aeval_ne_zero.1 : ℚ), (exists_specialization_aeval_ne_zero.2 : ℚ))).exists_maximal_ideal_of_valuation ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 hsq

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ScaledIndexMaps

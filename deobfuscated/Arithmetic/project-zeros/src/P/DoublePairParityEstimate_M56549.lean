module

public import P.ConstantSquareCornerBounds_M88703
public import P.ExistsFullRootPresentation_M72672
public import P.ExistsWeightApproximation_M67128
public import P.LocalizedIndicatorWeightSubEq_M07097

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LogSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem double_pair_parity_estimate : ∃ C : ℝ, ∀ (w : com_125.FlatUltrafilterModel) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (dou_100 : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R₀), (∀ v, w.A.type_a_weight_parity_condition (dou_100 v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((tra_117 hν dou_100 R₀ hz).exi_107.exi_113 ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (dou_100 v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, isi_100 (dou_100 v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.exists_unimodular_height_bound
  refine ⟨C, fun w k ν hν dou_100 R₀ hz hfin hk hR H hH h_arg_2908 h_loc_5653 => ?_⟩
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A k := com_125.bounded_ratio_data (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) dou_100 R₀ hz hfin (Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)))
    (fun v => Finset.le_sup (f := fun v => valued_linear_size (projective_point_matrix (ν v))) (Finset.mem_univ v))
  have hoff : E.uniform_polynomial_criterion ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [generators_eq_homogeneous_polynomial E.toData_1 (fun v => E.cast v)]
    simp [homogeneous_polynomial_of_coeffs, E, com_125.bounded_ratio_data, projective_point_matrix, h_loc_5653 v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact h_arg_2908 v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : tra_117 hν dou_100 R₀ hz = E.toData_1 := rfl
  rw [hE, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LogSum

module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.FilteredWeightApply_M38689
public import P.BoundedAndZeroSmul_M52753
public import P.BoundedParameterSetAtZero_M54249
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.BoundedAndZeroSmul_M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularDistribution_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_modular_weight_coordinate_bound : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ X : characteristic_locus → EquivariantDomainMap 𝓔 N, siegel_uniformization_1 X →
      isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_163 : Θ ^ 5000 ≤ sc.T := hS.theta_pow_le_scale
  have adj_101 : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) h_le_163
  have exc_101 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101 _
  have analytic_estimate_of_local_bounds : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans h_le_163) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.index_le_radius
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.kappa_le_theta (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have exh_100 : Real.log (Fintype.card (has_bounded_valuation_representation (κ := κ) Q)) ≤
      Fintype.card (NormalizedWeightCoordinates κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [has_bounded_valuation_representation, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (NormalizedWeightCoordinates κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q, siegel_uniformization_1 (exi_114 C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := Inv_100.proj_coordinate_eq (FiniteIndexData.square_corner_bounds_map 1 Prod.fst
      (FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite
        (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))) C X hCX
    unfold combine_invariant_families
    rw [e]
    have hB : siegel_uniformization_1 fun o => scale_valuation_representation (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      FiniteIndexData.uniformization_comp_1 padic_coefficient_condition_of_finite (exi_114 C X) hCX
    have hpi := ResidueSetMeasure.approximation_family_estimate hE.exists_small_power_specialization hS J _ hB
    have h_loc_20016 : siegel_uniformization_1 C := (uniform_pair_iff.1 hCX).1
    have hF := GaloisLogMeasure.valuation_square_log_bound w.A.toNormalizedMeasureAction h_loc_20016 (Z := C) (fun _ _ h => h)
    have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (has_bounded_valuation_representation (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C)]
    have h_loc_15309 : ∀ u : w.A.M.F, isi_100 (filtration_level_condition_bounded_filtration_map X u) ≤ isi_100 u := by
      intro u
      have h := ModularMeasures.dist_filtration_map_le_1 (W := w.A.toNormalizedMeasureAction) X u 0
      rw [WeightFiltrationSplitting.filtration_map_eq_self (FiniteIndexData.bounded_parameter_set_zero_2 X)] at h
      unfold isi_100
      exact h
    refine (h_loc_15309 _).trans ((prime_power_residue_family_condition.FiniteMeasureSum_3.uniformization_weighted_bound _ _).trans ?_)
    rw [gauss_valuation_smul, NNReal.coe_one, one_mul]
    have h_loc_19862 : isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => scale_valuation_representation (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show isi_100 ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => scale_valuation_representation (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ≤ _
    linarith
  · unfold combine_invariant_families
    show isi_100 (Inv_100.evaluate_invariant_family _ X) ≤ _
    rw [Inv_100.evaluate_invariant_family, dif_neg hC]
    simpa using exc_101

end ExtendedRiemannHypothesis_1.Filter.ModularDistribution_2

end

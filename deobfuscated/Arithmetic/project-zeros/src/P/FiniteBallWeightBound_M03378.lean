module

public import P.BilinearOperationBound_M26065
public import P.PrimeWeightTransfer_M64957
public import P.MatrixFactorZero_M50049
public import P.UniformizationRowSum_M01645
public import P.DisjointOfIndexNe_M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

namespace HadamardMatrix

theorem finite_ball_weight_bound (g : FiniteSetWithZeroAndFinset) {m n : ℕ} (hmn : m ≤ n) (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates 1 m) :
    com_125.nonnegative_function_family_bound n (SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.tendsto_centered_value_log i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem normalized_ball_weight_1 (g : FiniteSetWithZeroAndFinset) {m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates 1 m) (j : ℕ) (μ : ℝ) :
    SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, hi, h_loc_12518⟩ := hμ
    unfold SignedPairingIdentities.finite_ball_weight_3
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem h_loc_12518, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.tendsto_centered_value_log b := fun h => Set.disjoint_left.mp (g.disjoint_of_index_ne hb) h h_loc_12518
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter α j μ = 0 := by
      unfold SignedPairingIdentities.finite_ball_weight_3
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.tendsto_centered_value_log i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end HadamardMatrix

theorem unit_coordinate_approximation_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (g : FiniteSetWithZeroAndFinset) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl linear_approximation_filter : ℕ) {N₁ : ℕ} [NeZero N₁]
    (continuous_measure_condition_3 : ∀ α : Unit × Fin (m + 1), w.InvariantPairApproximation sc N₁ (SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (h_ne_zero_180 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    siegel_scale_estimate sc (sc.τ / sc.T) (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (continuous_measure_condition_3 α).toEquivariantApproximation.toInv_100))
      (fun P E => if h : 7 ≤ (P : ℕ) then com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
    FiniteIndexData.cartier_image_condition (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (continuous_measure_condition_3 α).toEquivariantApproximation.toInv_100)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), com_125.nonnegative_function_family_bound sc.n (SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), α.2)) :=
    fun α => HadamardMatrix.finite_ball_weight_bound g hmn i₀ kl linear_approximation_filter _
  obtain ⟨h_loc_20222, log_height_rat_cast_le_1⟩ := complex_period_condition.PrimeConfiguration.prime_weight_transfer (w := w) (Φ := Unit) (r := m) aev_102 N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), α.2)) hst
    (fun α j μ => HadamardMatrix.normalized_ball_weight_1 g i₀ kl linear_approximation_filter _ j μ) continuous_measure_condition_3 hnm hN (fun _ => h_ne_zero_180)
  refine ⟨?_, log_height_rat_cast_le_1⟩
  intro X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h_loc_20222 X hX) le_rfl fun P _ h E hE h_loc_23715 => ?_
  have key : (if h : 7 ≤ (P : ℕ) then com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • complex_period_condition.marked_fiber_observable P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold complex_period_condition.marked_fiber_observable
    split_ifs with h7
    · rw [Finset.univ_unique, finset_sum_character_singleton]
      have h_loc_22855 : siegel_uniformization_1 fun o (l : Fin (m + 1)) => E o ((), l) :=
        siegel_uniformization_1.exists_integral_reindexing (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : optional_residue_weight (w.sys P h7) sc.n (fun l => SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun l => SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [optional_residue_weight, theta_signed_value, exists_unique_power_series_lift, Int.cast_zero, matrix_factor_zero, Matrix.one_mulVec]
      rw [e0]
      exact com_125.Cone.weighted_span_nnreal_smul (w.sys P h7) (fun i => hst ((), i)) _ h_loc_22855
    · rw [MetricCone.smul_zero_1]
  beta_reduce
  rw [key]
  exact h E hE h_loc_23715

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates

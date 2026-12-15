module

public import P.AdjointInvariantProjector_M93831
public import P.EqZeroOfDerivationRelation_M91936
public import P.NonnegativeFamilyBoundZero_M16394
public import P.UniformizationCoord_M01095
public import P.SiegelUniformizationCoordinate_M48199
public import P.RankPreservingEvaluationBound_M42909

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem invariant_pair_component_zero (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (hX : siegel_uniformization_1 (fun ω k => X k ω)) : (w.invariant_pair_value N J X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold com_125.FlatUltrafilterModel.invariant_pair_value com_125.FlatUltrafilterModel.invariant_approximation_element
  exact w.projection_sum_eq_zero_1 _ _ fun k _ => (J k.1).mean _ ((joint_iff_marginals_and_independence.mp hX).1 k)

theorem line_estimate_of_log_bound (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (hX : siegel_uniformization_1 (fun ω k => X k ω)) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) :
    (w.line_estimate_of_local_max N t Ω P A X).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (w.line_estimate_of_local_max N t Ω P A X) ≤ t * Real.sqrt (N * A.card * (Real.log P + z)) := by
  classical
  rw [ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.PrimeDistribution_4.line_estimate_eq_character_sum w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun k ω => X k ω)).mp hX
  have hc := fun k => ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.PrimeDistribution_4.weighted_residue_sum_bound w Ω P X hX
    (fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal) k
  refine ⟨w.projection_sum_eq_zero_1 _ _ fun k _ => (hc k).1, ?_⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have h_le_110 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hper : ∀ k : σ × Fin N, isi_100 ((if k.1 ∈ A then t else 0).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0 := by
    intro k
    obtain ⟨-, -, hL, h_loc_24996⟩ := hc k
    have hle_101 := entropy_le_of_observable (hU k).1 h_loc_24996
    have hle_122 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := com_125.entropy_le_log_card_of_loc (hU k).1
    rw [ZMod.card] at hle_122
    have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        Real.log (P : ℕ) + z := by
      rw [local_value_sq_eq hL]; linarith [hq k.1]
    rw [gauss_valuation_smul, mul_pow]
    split_ifs with hk
    · rw [Real.coe_toNNReal t ht]
      exact mul_le_mul_of_nonneg_left dimension_eq_1 (sq_nonneg _)
    · simp
  have h_loc_18314 : (0 : ℝ) ≤ N * A.card * (Real.log (P : ℕ) + z) := by
    rcases A.eq_empty_or_nonempty with hA | ⟨α, -⟩
    · simp [hA]
    · have h0 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have hz : 0 ≤ Real.log (P : ℕ) + z := by linarith [hq α]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
  have hsum : ∑ k : σ × Fin N, (if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0) =
      t ^ 2 * (N * A.card * (Real.log (P : ℕ) + z)) := by
    have key : ∀ c : ℝ, ∑ k : σ × Fin N, (if k.1 ∈ A then c else 0) = N * A.card * c := by
      intro c
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : σ, ∑ _y : Fin N, (if x ∈ A then c else 0) = N * (if x ∈ A then c else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [key]
    ring
  have h2 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt h_loc_18314, ← hsum]
    exact Finset.sum_le_sum fun k _ => hper k
  calc _ = Real.sqrt (isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ Real.sqrt ((t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * Real.sqrt (N * A.card * (Real.log P + z)) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

theorem family_mass_le_exp_sub_one {g : FiniteSetWithZeroAndFinset} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (ht : g.is_ball_bound b)
    (h1 : ∀ m μ, b m μ ≤ 1) : family_mass n b ≤ n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
  have hβ := g.beta_condition
  have number_field_polynomial_4 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have hsub : ∀ i < g.K, g.tendsto_centered_value_log i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
    intro i hi μ hμ
    obtain ⟨h1, h2⟩ := hμ
    constructor
    · calc g.β ≤ g.β * Real.exp (i * g.η) :=
            le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le))
        _ < μ := h1
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le)
      have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ m μ, (b m μ : ℝ) ≤ (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]; exact_mod_cast h1 m μ
    · rw [Set.indicator_of_notMem hμ, ht.2 m μ (fun i hi h_loc_12518 => hμ (hsub i hi h_loc_12518))]; simp
  have hint : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤ g.β * (Real.exp (g.K * g.η) - 1) := by
    intro m
    have h_loc_18809 : Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) ∩ Set.Ioi 0 = Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) :=
      Set.inter_eq_left.2 fun μ h => lt_trans hβ h.1
    calc ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _) ?_
            (Filter.Eventually.of_forall fun μ => exists_ad_nilpotent_eigenvector_of_row_pairings m μ)
          refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, h_loc_18809, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
      _ = g.β * (Real.exp (g.K * g.η) - 1) := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, h_loc_18809,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
              (le_mul_of_one_le_right hβ.le number_field_polynomial_4)]
          ring
  unfold family_mass
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ _m ∈ Finset.range n, g.β * (Real.exp (g.K * g.η) - 1) := Finset.sum_le_sum fun m _ => hint m
    _ = n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem projection_sum_smul_eq_zero {ι : Type} (s : Finset ι) (c : ℝ≥0) (p : ι → w.A.M.F) (hp : ∀ i ∈ s, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (prime_power_fiber_scaling_finset_sum s fun i => c • p i).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  exact w.projection_weighted_sum_eq_zero s (fun _ => c) p hp

theorem eq_zero_of_derivation_relation (P : Nat.Primes) (n : w.A.X P) : (w.A.pl P).b 0 n = 0 := by
  exact com_125.eq_zero_of_derivation_relation P n

theorem invariant_pair_value_zero [IsEmpty σ] (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) : w.invariant_pair_value N J X = 0 := by
  unfold com_125.FlatUltrafilterModel.invariant_pair_value com_125.FlatUltrafilterModel.invariant_approximation_element
  rw [Finset.univ_eq_empty]
  simp only [prime_power_fiber_scaling_finset_sum, Finset.toList_empty, List.map_nil, List.foldr_nil]

end ExtendedRiemannHypothesis_1.ResidueIntegral

end

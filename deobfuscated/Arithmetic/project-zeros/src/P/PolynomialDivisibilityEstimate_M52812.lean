module

public import P.ParameterIdentities_M29847
public import P.DegreeLeSumLocal_M42083
public import P.AevalNeZeroOfInvariantSpecialization_M49936
public import P.ExistsNonnegativeThreshold_M54848
public import P.MatrixCoordinateSqrtBound_M62688
public import P.FixedPairMatrixEstimate_M08693
public import P.ExistsEqOfMixedMoments_M78848

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace IntegralNodeData

theorem polynomial_divisibility_estimate : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (F : IntegralNodeData A k) (a H : ℕ) (c : FixedPairDecomposition A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.local_pair_relation →
      (1 / k : ℝ) * ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.monodromy_comparison_condition +
          6 * (2 * F.local_pair_relation : ℕ) * ∑ v, F.CompatibleLieEmbedding v * pair_error c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.local_pair_relation : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
            F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.local_pair_relation : ℕ) * Real.log (2 * a * H * k * (2 * F.local_pair_relation : ℕ)) := by
  obtain ⟨C, hC⟩ := degree_le_sum_local
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb h_mem_1178 => ?_⟩
  have h_le_1087 : ∀ v ℓ, 0 ≤ F.padic_order_mul_log_prime v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, h_ne_zero_1249, h_loc_12994, hθ⟩ := reindexed_weighted_element.exists_nonnegative_threshold c hκ hb F.local_pair_relation F.node (fun v ℓ => F.padic_order_mul_log_prime v ℓ) h_le_1087
    (fun v => IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs)
  have hdisc : ∀ v, F.scaled_ball_mean_le_integral v ≠ 0 := by
    intro v
    unfold IntegralNodeData.scaled_ball_mean_le_integral IntegralNodeData.indexed_int_polynomial
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.CompatibleLieEmbedding v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (satisfying_model_sequence c κ F.local_pair_relation θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (satisfying_model_sequence c κ F.local_pair_relation θ i).polynomial_measure_principle := fun i => c.deg _
  have hloc := F.embedding_sum_lower_bound d hb h_mem_1178 hB hfin
  have h_loc_9143 := hC A d k F a H ha hH hn hu
  have hz : ∀ v, is_bounded_integral_filtration (F.E.z v) F.local_pair_relation := fun v => by
    have h := F.E.int v
    rwa [F.r_eq_of_denominator_ne_zero v] at h
  have h_le_3629 : ∀ v, _ := fun v => fixed_pair_matrix_estimate A.mass c (F.E.det v) hκ hb h_mem_1178 h_ne_zero_1249 h_loc_12994 (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ pair_error c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold pair_error
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.local_pair_relation : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.CompatibleLieEmbedding v * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 ≤ model_sequence_weight F.local_pair_relation b (satisfying_model_sequence c κ F.local_pair_relation θ) * ∑ v, F.CompatibleLieEmbedding v +
      2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ v, F.CompatibleLieEmbedding v * pair_error c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_le_3629 v).2 (hΛ v)
    have hzs : F.bounded_complexity_polynomial_locus v = (F.E.z v).represents_ultralimit_scalar_action F.local_pair_relation := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ v, F.CompatibleLieEmbedding v * F.delta b (satisfying_model_sequence c κ F.local_pair_relation θ) v ≤
      2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ v, F.CompatibleLieEmbedding v * pair_error c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_le_3629 v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ v, F.CompatibleLieEmbedding v * pair_error c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.local_pair_relation : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
        F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.local_pair_relation : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
        F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [h_loc_9143, hloc, h1, h2, h3, h4, h5]

theorem polynomial_divisor_estimate : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (F : IntegralNodeData A k) (a H : ℕ) (k' : ℕ)
    (D' : weighted_atlas_transform.Data_1 A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.local_pair_relation →
    (∀ v, D'.uniform_polynomial_criterion (matrix_coordinate_pair (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.monodromy_comparison_condition +
          6 * (2 * F.local_pair_relation : ℕ) * ∑ v, F.CompatibleLieEmbedding v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v))) + b) +
          2 * (2 * F.local_pair_relation : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
            F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ D'.exi_107 (F.node v : ZMod ℓ) b +
          C * k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.local_pair_relation : ℕ) * Real.log (2 * a * H * k * (2 * F.local_pair_relation : ℕ)) := by
  obtain ⟨C, hC⟩ := polynomial_divisibility_estimate
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb h_mem_1178 hoff => ?_⟩
  have matrix_comparison_of_local_data : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.exi_107 (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v)))
    ha hH hn hu matrix_comparison_of_local_data hb h_mem_1178
  have scaled_root_bound : ∀ v, pair_error D'.exi_107 (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v))) + b := by
    intro v
    unfold pair_error
    have hc := LocalPeriodChart.matrix_coordinate_sqrt_bound A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [scaled_root_bound] at h
  exact h

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions

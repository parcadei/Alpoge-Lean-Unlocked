module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.DomainWeightFiberBound_M34272
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.ModularWitness

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_common_modulus_approximation : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ) (C : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : marked_geometric_fiber,
      FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := NormalizedWeightCoordinates κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter C h_loc_18029 N₁ _
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_loc_18029.radius_eq_scaled_exp]
    have := g.beta_condition
    positivity
  set L : ℝ := Real.log (Fintype.card (NormalizedWeightCoordinates κ m → ZMod N₁)) with h_loc_21268
  have h_lt_325 : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with h_arg_14565
  have hσ : 1 ≤ σ := by linarith
  have h_loc_11943 : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with h_arg_13908
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_arg_13908, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h_lt_505 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  intro X hX
  obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (Z := X) hX.1 hσ hδ hδ₁ ((entropy_le_log_card_of_loc hX.1).trans h_loc_11943)
  refine ⟨bounded_weighted_family_estimate v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (bounded_weighted_family_estimate v)
    refine filtration_level_condition.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have h_loc_19898 : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 h_lt_505
    calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_8932 h_loc_19898) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (bounded_weighted_family_estimate v • ((m : ℝ≥0) • y)) (bounded_weighted_family_estimate v • ((m : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)) ≤ (sc.T)⁻¹
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
    have h_loc_17929 : ((m : ℝ≥0) : ℝ) * dist y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left h_loc_14963 hm0
    have h_loc_20134 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [h_arg_13908, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul h_loc_8932 (h_loc_17929.trans h_loc_20134) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end ExtendedRiemannHypothesis_1.Filter.ResidueSums_1.ModularWitness

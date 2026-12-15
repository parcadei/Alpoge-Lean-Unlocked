module

public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
import P.EquivariantPrimeMeasureBound_M67114
import P.SignOrderOfMeasurableDepth_M69373
import P.UniformizationRowSum_M79322
import P.MatrixFactorZero_M50049
import P.UniformizationRowSum_M01645
import P.NonnegativeFamilyBoundAdd_M59085
import P.DisjointOfIndexNe_M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeCountingMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

private theorem ball_column_of_index_lt {r m k n i₀ kl linear_approximation_filter : ℕ} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} (pairing_neg_left : ∀ μ, ball_scale_bound_1 g f μ ≤ n)
    (h_loc_13721 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + linear_approximation_filter) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < ball_scale_bound_1 g f μ) :
    bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter i j μ = IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i j μ := by
  classical
  have hpos : ball_scale_bound_1 g f μ ≠ 0 := by omega
  obtain ⟨t, _, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.tendsto_centered_value_log t := by
    by_contra hc
    exact eva_108 (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact eva_108 (by simp [hc])
  obtain ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩ := h_loc_13721 t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (pairing_neg_left μ))
  have hnt : SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold SignedPairingIdentities.finite_ball_weight_3
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, height_pair_one⟩)]
    · simp [if_pos mem_base_of_mem_dvr_localizations, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.tendsto_centered_value_log t' := fun hc => Set.disjoint_left.1 (FiniteSetWithZeroAndFinset.disjoint_of_index_ne g ht') hc hμt
      simp [hno]
  simp only [bilinear_operation_bound, IsSaturated_1.CoordinateComplexityBounds, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem ball_scale_coordinate_complexity {r m k n i₀ kl linear_approximation_filter : ℕ} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} (pairing_neg_left : ∀ μ, ball_scale_bound_1 g f μ ≤ n)
    (h_loc_13721 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + linear_approximation_filter) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i j μ ≤ bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter i j μ := by
  by_cases hij : (i : ℕ) + j < ball_scale_bound_1 g f μ
  · exact (ball_column_of_index_lt pairing_neg_left h_loc_13721 i j μ hij).ge
  · simp only [IsSaturated_1.CoordinateComplexityBounds, if_neg hij]
    positivity

private theorem bilinear_operation_inner_product_bound {p : ℕ} [Fact p.Prime] {r m k n i₀ kl linear_approximation_filter : ℕ} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ}
    (pairing_neg_left : ∀ μ, ball_scale_bound_1 g f μ ≤ n) (h_loc_13721 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + linear_approximation_filter) (i : Fin (m + 1)) :
    com_125.Cone.sum_100 p n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter i) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i) =
      com_125.Cone.sum_100 p n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i) := by
  unfold com_125.Cone.sum_100
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Ari_102.Pri_101.pri_101]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < ball_scale_bound_1 g f μ
  · rw [show com_125.mat_100 p (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter i j) μ = com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i j) μ by
      unfold com_125.mat_100 Set.indicator
      rw [ball_column_of_index_lt pairing_neg_left h_loc_13721 i j μ hij]]
  · have h0 : com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i j) μ = 0 := by
      simp [com_125.mat_100, Set.indicator_apply, IsSaturated_1.CoordinateComplexityBounds, hij]
    simp [h0]

theorem prime_ball_weight_bound {w : com_125.FlatUltrafilterModel} {n : ℕ} {ϖ : ℝ≥0} {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {r m k i₀ kl linear_approximation_filter : ℕ}
    (uniform_intermediate_valuation_condition_1 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : IsSaturated_1.SupportedCountingFunction P n ϖ (ball_scale_bound_1 g f)) (h_loc_13721 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + linear_approximation_filter)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : observable_family_close δ (IsSaturated_1.exists_congruent_factor (w.sys P h7) n ϖ m k (ball_scale_bound_1 g f))
      (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter))) :
    observable_family_close (√(4 * δ * √(sign_order_distance P n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)))))
      (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f))) (IsSaturated_1.exists_congruent_factor (w.sys P h7) n ϖ m k (ball_scale_bound_1 g f)) := by
  classical
  have hW : com_125.pri_102 := w.exists_int_of_linear_tests
  have hmn : m ≤ n := by omega
  have pairing_neg_left : ∀ μ, ball_scale_bound_1 g f μ ≤ n := hB.le
  have ha : ∀ i, com_125.nonnegative_function_family_bound n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) i) := IsSaturated_1.sign_order_of_measurable_depth hB
  have hb : ∀ i, com_125.nonnegative_function_family_bound n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter i) := fun i => by
    have hsplit : bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter i = ((5 * r - k : ℕ) : ℝ≥0) • com_125.Cone.pri_103 n 1 +
        (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i) := by
      funext j μ
      simp only [bilinear_operation_bound, Pi.add_apply, Pi.smul_apply, smul_eq_mul, com_125.Cone.pri_103]
      split_ifs <;> simp
    rw [hsplit]
    exact com_125.Cone.FixedPairDecomposition.nonnegative_family_bound_add_3 (PrimeGrowthEstimates.family_bound_smul_of_le (PrimeGrowthEstimates.projection_bound_of_measurable n) _)
      (PrimeGrowthEstimates.family_bound_smul_of_le (PrimeGrowthEstimates.finite_ball_weight_bound g hmn i₀ kl linear_approximation_filter _) _)
  have he : ∀ E : characteristic_locus → Fin (m + 1) → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 E →
      matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter) E)
               (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) E) -
        matrix_family_bilinear_form (IsSaturated_1.exists_congruent_factor (w.sys P h7) n ϖ m k (ball_scale_bound_1 g f) E)
          (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) E) ≤ 0 := by
    intro E hE
    rw [com_125.Cone.bilinear_form_eq_sum (w.sys P h7) hb ha hE]
    have h1 := IsSaturated_1.coordinate_order_distance_bound (w.sys P h7) hW h7 hn hϖ hB uniform_intermediate_valuation_condition_1 hE
    have h2 : theta_signed_value (w.sys P h7) n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) E 0 =
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) E := by
      unfold theta_signed_value
      congr 1
      funext ω
      simp [exists_unique_power_series_lift, matrix_factor_zero]
    rw [h2] at h1
    have h3 : ∑ α, com_125.Cone.sum_100 P n (bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter α) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) α) =
        sign_order_distance P n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) := by
      unfold sign_order_distance
      exact Finset.sum_congr rfl fun α _ => bilinear_operation_inner_product_bound pairing_neg_left h_loc_13721 α
    rw [h3]
    linarith
  have key := IsSaturated_1.equivariant_prime_measure_bound (w.sys P h7) hW ha hb (fun i j μ _ => ball_scale_coordinate_complexity pairing_neg_left h_loc_13721 i j μ)
    (IsSaturated_1.congruent_factor_equiv (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, com_125.Cone.sum_100 P n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) α)
      (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f) α)) = 4 * δ * √(sign_order_distance P n (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f)) (IsSaturated_1.CoordinateComplexityBounds r m k (ball_scale_bound_1 g f))) := by
    simp only [sign_order_distance, mul_zero, zero_add]
  rwa [hfin] at key

end ExtendedRiemannHypothesis_1.Full_1.PrimeCountingMeasure_4

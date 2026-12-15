module
public import P.FiniteSystemHypotheses_M70976
public import P.WeightIntegralEqDoubleSum_M09873

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.GlobalMass
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem split_two_indices_none (x y : ν) (hxy : x ≠ y) : split_two_indices x y hxy none = x := rfl

omit [Fintype ν] in
theorem split_indices_of_selected (x y : ν) (hxy : x ≠ y) (u : Unit) : split_two_indices x y hxy (some (.inr u)) = y := rfl

theorem concatenate_intervals_apply_2 {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) (m : ℕ) :
    S.concatenate_intervals m μ = if m < S.f i then S.φ i else 0 := by
  unfold ValuativeRankOneBounds.concatenate_intervals
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.tendsto_centered_value_log j := fun h => Set.disjoint_left.mp (ContinuousFieldMeasure.disjoint_of_index_ne g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem interval_profile_zero_of_outside {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) (m : ℕ) :
    S.concatenate_intervals m μ = 0 := by
  unfold ValuativeRankOneBounds.concatenate_intervals
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem interval_profile_eq_ite {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.concatenate_intervals m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [concatenate_intervals_apply_2 S hi hμ, h1]
  split_ifs <;> simp

theorem measurable_interval_concatenation {g : FiniteSetWithZeroAndFinset} (S : ValuativeRankOneBounds g) (m : ℕ) : Measurable fun μ => (S.concatenate_intervals m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.tendsto_centered_value_log i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem mem_interval_of_cutoff_ne {g : FiniteSetWithZeroAndFinset} {A B : ValuativeRankOneBounds g} {lo hi : ℝ} (hD : rank_one_interval_comparison A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.tendsto_centered_value_log i) (eva_108 : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 eva_108
  have hμ' := hμ
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμ'
  unfold ball_scale at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem interval_difference_dichotomy {g : FiniteSetWithZeroAndFinset} {A B : ValuativeRankOneBounds g} {lo hi : ℝ} (hD : rank_one_interval_comparison A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i ∧ A.f i ≠ B.f i ∧ (A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, h_loc_21171, hμ⟩ := h
    obtain ⟨h_loc_1601, h2, h3, -⟩ := hD i
    rw [interval_profile_eq_ite A h_loc_21171 hμ (hφ i), interval_profile_eq_ite B h_loc_21171 hμ (by rw [← h_loc_1601]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases weight_le : m < B.f i
      · left; simp [hA, weight_le]
      · right; exact ⟨i, h_loc_21171, hμ, by omega, by simp [hA, weight_le]⟩
    · have weight_le : ¬ m < B.f i := by omega
      left; simp [hA, weight_le]
  · push Not at h
    left; simp [interval_profile_zero_of_outside A h, interval_profile_zero_of_outside B h]

theorem interval_difference_bounds {g : FiniteSetWithZeroAndFinset} {A B : ValuativeRankOneBounds g} {lo hi fin_100 : ℝ} (hD : rank_one_interval_comparison A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_measurable_7 : 0 ≤ fin_100) (m : ℕ) (μ : ℝ) :
    0 ≤ fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ) ∧
      fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => fin_100) μ := by
  rcases interval_difference_dichotomy hD hφ m μ with h0 | ⟨i, -, hμ, eva_108, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => h_measurable_7) μ⟩
  · have hw := mem_interval_of_cutoff_ne hD hμ eva_108
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨h_measurable_7, le_rfl⟩

theorem weighted_interval_difference_le {g : FiniteSetWithZeroAndFinset} {A B : ValuativeRankOneBounds g} {lo hi fin_100 : ℝ} (hD : rank_one_interval_comparison A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_measurable_7 : 0 ≤ fin_100) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => fin_100) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i, h_loc_21171, h_loc_12518⟩ := hμ
    obtain ⟨h_loc_1601, h2, h3, -⟩ := hD i
    have hAv := interval_profile_eq_ite A h_loc_21171 h_loc_12518 (hφ i)
    have h_loc_12674 := interval_profile_eq_ite B h_loc_21171 h_loc_12518 (by rw [← h_loc_1601]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ) = 0 := fun m => by simp [hAv, h_loc_12674, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => h_measurable_7) μ
    · have hw := mem_interval_of_cutoff_ne hD h_loc_12518 he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ)
          ≤ ∑ m ∈ Finset.range n, fin_100 * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ h_measurable_7
            rw [hAv, h_loc_12674]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ fin_100 := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [h_measurable_7]
  · push Not at hμ
    simp only [interval_profile_zero_of_outside A hμ, interval_profile_zero_of_outside B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => h_measurable_7) μ

theorem sum_integral_interval_difference_le {g : FiniteSetWithZeroAndFinset} {A B : ValuativeRankOneBounds g} {lo hi fin_100 : ℝ} (hD : rank_one_interval_comparison A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_measurable_7 : 0 ≤ fin_100) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ) ≤ fin_100 * hi := by
  have h_loc_6318 : Integrable ((Set.Ioc lo hi).indicator fun _ => fin_100) := by
    have hc : IntegrableOn (fun _ : ℝ => fin_100) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' h_loc_6318.restrict
      (measurable_const.mul ((measurable_interval_concatenation A m).sub (measurable_interval_concatenation B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (interval_difference_bounds hD hφ h_measurable_7 m μ).1]
        exact (interval_difference_bounds hD hφ h_measurable_7 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, fin_100 * ((A.concatenate_intervals m μ : ℝ) - B.concatenate_intervals m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => fin_100) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) h_loc_6318.restrict
          (fun μ => weighted_interval_difference_le hD hφ h_measurable_7 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => fin_100) μ :=
        setIntegral_le_integral h_loc_6318 (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => h_measurable_7) μ)
    _ ≤ fin_100 * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) h_measurable_7

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {fin_100 : ℝ}
  {integer_index_set : NumberFieldScaleData w sc g c (FiniteSystemHypotheses x y) Unit (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y)}

variable {lo hi : ℝ}

theorem galois_interval_bound (h : galois_interval_comparison (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_measurable_7 : g.β ≤ fin_100)
    (h_loc_14421 : fin_100 ≤ lo ∨ fin_100 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ fin_100 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ eva_108
  rw [hA τ, hB τ] at eva_108 ⊢
  rcases interval_difference_dichotomy hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 eva_108
  · rw [h1, mul_one]
    have hw := mem_interval_of_cutoff_ne hD hμ hne'
    have h_le_5599 : fin_100 ≤ lo := h_loc_14421.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.beta_condition.le (one_le_pow₀ hT)).trans h_measurable_7, h_le_5599.trans hw.1.le⟩

theorem galois_interval_comparison_estimate (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) (h : galois_interval_comparison (g := g) a x y τ lo hi) : integer_index_set.NumberFieldApproximationData lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_loc_22387
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ eva_108
  simp only [ha, hτ, split_two_indices_none, split_indices_of_selected, hA, hB] at eva_108
  rcases interval_difference_dichotomy hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 eva_108
  · exact (mem_interval_of_cutoff_ne hD hμ hne').imp le_of_lt id

theorem measure_estimate_of_compatibility (h_loc_22387 : pair_scale_construction x y hxy X a τ fin_100 integer_index_set) (h : galois_interval_comparison (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : integer_index_set.D₁ ≤ integer_index_set.fin_100 * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_loc_22387
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have h_le_7560 : 0 ≤ integer_index_set.fin_100 := g.beta_condition.le.trans integer_index_set.beta_le_mul
  have hb : ∀ m μ, ((integer_index_set.b (none, integer_index_set.τ) m μ : ℝ) - integer_index_set.b (some (.inr integer_index_set.j), integer_index_set.τ) m μ) =
      integer_index_set.fin_100 * (((A τ).concatenate_intervals m μ : ℝ) - (B τ).concatenate_intervals m μ) := by
    intro m μ
    simp only [NumberFieldScaleData.b, ha, hτ, split_two_indices_none, split_indices_of_selected, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ h_le_7560]
    ring
  unfold NumberFieldScaleData.D₁ profile_comparison_1
  simp only [hb]
  exact sum_integral_interval_difference_le hD hφ h_le_7560 hlo.1 hlo.2 sc.n

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2.GlobalMass

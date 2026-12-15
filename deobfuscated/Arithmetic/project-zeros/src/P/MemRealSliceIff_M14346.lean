module
public import P.ExistsAnnihilatorModPrincipal_M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem centered_log_sets_disjoint (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i < j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.inv_sq_pos.le)
  have := mul_le_mul_of_nonneg_left e g.beta_condition.le
  linarith

private theorem centered_log_pair_bound (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact centered_log_sets_disjoint g h
  · exact (centered_log_sets_disjoint g h).symm

private theorem mem_real_slice_iff (E : BlowupSequenceOpenCover L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendsto_centered_value_log i) :
    μ ∈ E.real_slice j ↔ i ∈ E.eli_100 j := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (centered_log_pair_bound E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem index_unique_of_mem (E : BlowupSequenceOpenCover L) {t j j' : ℕ} (h : t ∈ E.eli_100 j) (h' : t ∈ E.eli_100 j') :
    j = j' := by
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.two_le_threshold
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem real_slice_index_unique (E : BlowupSequenceOpenCover L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.real_slice j)
    (h' : μ ∈ E.real_slice j') : j = j' := by
  have h0 := h
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact index_unique_of_mem E ht ((mem_real_slice_iff E hμt).mp h')

private theorem measurable_set_real_slice (E : BlowupSequenceOpenCover L) (j : ℕ) : MeasurableSet (E.real_slice j) := by
  simp only [BlowupSequenceOpenCover.real_slice]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log]
    exact measurableSet_Ioc

theorem power_series_condition_of_eigenvalue (E : BlowupSequenceOpenCover L) {m r : ℕ} {f : BlowupSequenceOpenCover.PolynomialListBounds L} (h : E.ProjectiveKobayashiChain m r f) : galois_weight_type.power_series_evaluation_condition E.g m (E.exists_multiple_of_eigenvalue_mem f) := by
  obtain ⟨F, ⟨-, -, hle⟩, h_le_5518⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => h_le_5518 ▸ hle r le_rfl τ j
  intro τ
  have h_le_3549 : ∀ k μ, E.exists_multiple_of_eigenvalue_mem f τ k μ ≤ 1 := by
    intro k μ
    simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    by_cases hex : ∃ j ∈ Finset.range E.preserves_product_and_polynomial, μ ∈ E.real_slice j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ eva_108
        have hμ' : μ ∉ E.real_slice j' := fun h' => eva_108 (real_slice_index_unique E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, h_le_3549⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    h_le_3549⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
      (if k < f τ j then (E.real_slice j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (measurable_set_real_slice E j)
    · exact measurable_const
  · simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.real_slice j ↔ μ' ∈ E.real_slice j :=
      (mem_real_slice_iff E hμ).trans (mem_real_slice_iff E hμ').symm
    by_cases hj : μ ∈ E.real_slice j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h_loc_6509 : μ ∉ E.real_slice j := by
      intro combine_arithmetic_bounds
      simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion₂] at combine_arithmetic_bounds
      obtain ⟨t, ht, hμt⟩ := combine_arithmetic_bounds
      have h_loc_17870 : j < E.preserves_product_and_polynomial := Finset.mem_range.mp hj
      have backward_orbit_weight_2 : t < E.g.K := by
        simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.preserves_product_and_polynomial * E.N₁ := Nat.mul_le_mul_right _ h_loc_17870
        have h4 := E.canonical_order_change_frame
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t backward_orbit_weight_2 hμt
    simp [Set.indicator_of_notMem h_loc_6509]

end ExtendedRiemannHypothesis_1.NumberFieldMeasures

end

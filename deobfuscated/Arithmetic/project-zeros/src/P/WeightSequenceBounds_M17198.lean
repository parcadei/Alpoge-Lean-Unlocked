module

public import P.LocalizedIndicatorWeightSubEq_M59447

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem weight_sequence_power_series_condition (F : E.WeightSequenceData) (j : ℕ) : galois_weight_type.power_series_evaluation_condition E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hη : 0 < E.g.η := E.g.inv_sq_pos
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_1198 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have exists_square_parameter_configuration : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.step_eq_zero_or_bounded n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le exists_square_parameter_configuration
  have h_le_835 : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.alpha_le_one n).trans (F.sigma_le_beta_mul_z n)
  have h_loc_18428 : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.tendsto_centered_value_log t → μ ∈ E.g.tendsto_centered_value_log t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have hlo_102 : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.tendsto_centered_value_log t → (μ ∈ E.real_slice F.i ↔ t ∈ E.eli_100 F.i) := by
    intro t μ hμ
    simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (h_loc_18428 _ _ _ hμ' hμ) (h_loc_18428 _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.canonical_order_change_frame, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.relfinrank_and_pow_lt_char
  have h_lt_608 : ∀ t ∈ E.eli_100 F.i, t < E.g.K := by
    intro t ht
    simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.real_slice F.i) := by
    unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.real_slice
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.real_slice F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WeightSequenceData.e ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_of_sequence
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_ne_zero_1198).mpr (h_le_835 _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.coeff_eq_zero_of_ge _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.eli_100 F.i
      · rw [Set.indicator_of_mem ((hlo_102 t μ hμ).mpr h1), Set.indicator_of_mem ((hlo_102 t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((hlo_102 t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((hlo_102 t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.real_slice F.i := by
        intro h
        simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (h_lt_608 t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_ne_zero_1198).mpr (h_le_835 _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem weight_eq_zero_of_rank_le (F : E.WeightSequenceData) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.coeff_eq_zero_of_ge _ (by omega)
  simp [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WeightSequenceData.e, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_of_sequence, this]

theorem error_successor_interlacing (F : E.WeightSequenceData) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hβ : 0 < E.g.β := E.g.beta_condition
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_1198 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have exists_square_parameter_configuration : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.step_eq_zero_or_bounded n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le exists_square_parameter_configuration
  simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WeightSequenceData.e, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_of_sequence, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) h_ne_zero_1198.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem weight_exponent_eq_of_ne (F : E.WeightSequenceData) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WeightSequenceData.e, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_of_sequence, h]

theorem scaled_weight_difference_bounds (F : E.WeightSequenceData) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.measure_scale_2 F.i ≤ μ ∧ μ ≤ witt_root_weight E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hβ : 0 < E.g.β := E.g.beta_condition
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_1198 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have exists_square_parameter_configuration : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.step_eq_zero_or_bounded n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le exists_square_parameter_configuration
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.coeff_eq_zero_of_ge (n + F.r) (by omega)] at h1
    exact h1
  simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WeightSequenceData.e, ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_of_sequence, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.real_slice F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) h_ne_zero_1198.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) h_ne_zero_1198.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have eva_108 : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.measure_scale_2 F.i := by
      rcases F.step_eq_zero_or_bounded (m + k) with h0 | h0
      · exact absurd h0 eva_108
      · exact h0
    simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.inv_sq_pos
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have nor_101 : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have hei_109 : E.measure_scale_2 F.i ≤ μ := by
      have : E.measure_scale_2 F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.measure_scale_2; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ witt_root_weight E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ witt_root_weight E F.i := by
        unfold witt_root_weight; gcongr
      linarith [hμt.2]
    have h_loc_10516 : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨h_loc_10516.trans h1, h2.trans hei_109, hei_109, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem weight_sequence_bounds (F : E.WeightSequenceData) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.measure_scale_2 F.i ∧ E.measure_scale_2 F.i ≤ witt_root_weight E F.i ∧ witt_root_weight E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      witt_root_weight E F.i / E.measure_scale_2 F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hη : 0 < E.g.η := E.g.inv_sq_pos
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hN : 2 ≤ E.N₁ := E.two_le_threshold
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.canonical_order_change_frame, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.relfinrank_and_pow_lt_char
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have nor_101 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have h_lt_1300 : 0 < E.measure_scale_2 F.i := by unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.measure_scale_2; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.measure_scale_2
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.measure_scale_2 witt_root_weight
    gcongr
  · unfold witt_root_weight
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.exp_le_pow_mul_exp
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ h_lt_1300]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.mul_eta_le
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.measure_scale_2 witt_root_weight
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure

end

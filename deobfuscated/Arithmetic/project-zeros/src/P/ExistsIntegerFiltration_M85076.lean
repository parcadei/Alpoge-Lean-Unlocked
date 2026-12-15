module

public import P.NormalizedWeightCoordinates_M68843

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12

open com_125 Ari_102 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def interval_sign_order (g : FiniteSetWithZeroAndFinset) (m i₀ kl linear_approximation_filter : ℕ) : SignOrderData m := fun i j μ =>
  ∑ i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter),
    if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.tendsto_centered_value_log i').indicator 1 μ else 0

theorem index_set_eq_second_component (g : FiniteSetWithZeroAndFinset) {κ m : ℕ} (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates κ m) :
    normalized_ball_weight g i₀ kl linear_approximation_filter α = interval_sign_order g m i₀ kl linear_approximation_filter α.2 := rfl

theorem exists_integer_filtration (g : FiniteSetWithZeroAndFinset) {a b : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (a * g.η)) (g.β * Real.exp (b * g.η))) :
    ∃ i ∈ Finset.Ico a b, μ ∈ g.tendsto_centered_value_log i := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have hq : 0 < μ / g.β := div_pos hμ0 hβ
  set x := Real.log (μ / g.β) / g.η with hx
  have h_le_3077 : x * g.η = Real.log (μ / g.β) := by rw [hx]; field_simp
  have hlo : (a : ℝ) < x := by
    have h3 : Real.exp (a * g.η) < μ / g.β := by
      rw [lt_div_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (a * g.η))]
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rw [Real.log_exp, ← h_le_3077] at h4
    exact lt_of_mul_lt_mul_right h4 hη.le
  have hhi : x ≤ b := by
    have h3 : μ / g.β ≤ Real.exp (b * g.η) := by
      rw [div_le_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (b * g.η))]
    have h4 := Real.log_le_log hq h3
    rw [Real.log_exp, ← h_le_3077] at h4
    exact le_of_mul_le_mul_right h4 hη
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg a) hlo
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
  refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    have ha : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hlo
    have hb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hhi
    omega
  · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hl : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hx0.le]
    have hu : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
    rw [hcast]
    constructor
    · have h4 : ((⌈x⌉₊ : ℝ) - 1) * g.η < Real.log (μ / g.β) := by
        rw [← h_le_3077]; exact mul_lt_mul_of_pos_right hl hη
      have h5 := Real.exp_lt_exp.mpr h4
      rw [Real.exp_log hq, lt_div_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp (((⌈x⌉₊ : ℝ) - 1) * g.η))]
    · have e : (⌈x⌉₊ : ℝ) - 1 + 1 = ⌈x⌉₊ := by ring
      rw [e]
      have h4 : Real.log (μ / g.β) ≤ (⌈x⌉₊ : ℝ) * g.η := by
        rw [← h_le_3077]; exact mul_le_mul_of_nonneg_right hu hη.le
      have h5 := Real.exp_le_exp.mpr h4
      rw [Real.exp_log hq, div_le_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp ((⌈x⌉₊ : ℝ) * g.η))]

theorem log_interval_index_unique_1 (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendsto_centered_value_log i) (h' : μ ∈ g.tendsto_centered_value_log i') : i = i' := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_loc_21736, h2'⟩ := h'
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have shifted_commutator_sandwich_eq_zero : Real.exp (i * g.η) < Real.exp ((i' + 1) * g.η) := by
    have := lt_of_lt_of_le h1 h2'
    exact lt_of_mul_lt_mul_left this hβ.le
  have mul_106 : Real.exp (i' * g.η) < Real.exp ((i + 1) * g.η) := by
    have := lt_of_lt_of_le h_loc_21736 h2
    exact lt_of_mul_lt_mul_left this hβ.le
  rw [Real.exp_lt_exp] at shifted_commutator_sandwich_eq_zero mul_106
  have l1 : (i : ℝ) < i' + 1 := lt_of_mul_lt_mul_right shifted_commutator_sandwich_eq_zero hη.le
  have exists_square_decomposition_of_quartic : (i' : ℝ) < i + 1 := lt_of_mul_lt_mul_right mul_106 hη.le
  have m1 : i < i' + 1 := by exact_mod_cast l1
  have dot_product_singleton_words : i' < i + 1 := by exact_mod_cast exists_square_decomposition_of_quartic
  omega

theorem one_le_index_of_cutoff (g : FiniteSetWithZeroAndFinset) {m i₀ kl linear_approximation_filter i' : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hi' : i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)) (hμ : μ ∈ g.tendsto_centered_value_log i')
    (hc : (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) : 1 ≤ interval_sign_order g m i₀ kl linear_approximation_filter i j μ := by
  unfold interval_sign_order
  have e : (if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.tendsto_centered_value_log i').indicator 1 μ else 0 : ℝ≥0) = 1 := by
    rw [if_pos hc, Set.indicator_of_mem hμ, Pi.one_apply]
  refine le_of_eq_of_le e.symm ?_
  exact Finset.single_le_sum
    (f := fun i' => if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.tendsto_centered_value_log i').indicator 1 μ else 0)
    (fun _ _ => zero_le) hi'

theorem one_le_ball_weight_of_index_lt (g : FiniteSetWithZeroAndFinset) {m i₀ kl linear_approximation_filter : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp ((i₀ : ℕ) * g.η)) (g.β * Real.exp (((i₀ + linear_approximation_filter : ℕ) : ℝ) * g.η)))
    (hij : (i : ℕ) + j < m) : 1 ≤ interval_sign_order g m i₀ kl linear_approximation_filter i j μ := by
  obtain ⟨i', hi', hμ'⟩ := exists_integer_filtration g hμ
  rw [Finset.mem_Ico] at hi'
  exact one_le_index_of_cutoff g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inl ⟨hi'.1, hij⟩)

theorem one_le_ball_weight (g : FiniteSetWithZeroAndFinset) {m i₀ kl linear_approximation_filter : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp ((i₀ : ℕ) * g.η)))
    (hj : j < m) : 1 ≤ interval_sign_order g m i₀ kl linear_approximation_filter i j μ := by
  obtain ⟨i', hi', hμ'⟩ := exists_integer_filtration g hμ
  rw [Finset.mem_Ico] at hi'
  exact one_le_index_of_cutoff g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inr ⟨hi'.2, hj⟩)

theorem ball_indicator_zero_or_one (g : FiniteSetWithZeroAndFinset) (m i₀ kl linear_approximation_filter : ℕ) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    interval_sign_order g m i₀ kl linear_approximation_filter i j μ = 0 ∨ interval_sign_order g m i₀ kl linear_approximation_filter i j μ = 1 := by
  unfold interval_sign_order
  by_cases h : ∃ i' ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), μ ∈ g.tendsto_centered_value_log i'
  · obtain ⟨i', hi', hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i' hi' (fun b _ hb => by
      have hnot : μ ∉ g.tendsto_centered_value_log b := fun h_loc_15469 => hb (log_interval_index_unique_1 g h_loc_15469 hμ)
      rw [Set.indicator_of_notMem hnot]
      split_ifs <;> rfl)]
    rw [Set.indicator_of_mem hμ, Pi.one_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    left
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Set.indicator_of_notMem (h b hb)]
    split_ifs <;> rfl

theorem ball_weight_level_condition (g : FiniteSetWithZeroAndFinset) {m n : ℕ} (hmn : m ≤ n) (i₀ kl linear_approximation_filter : ℕ) : sign_order_condition_1 n (interval_sign_order g m i₀ kl linear_approximation_filter) := by
  intro i
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold interval_sign_order
    refine Finset.measurable_sum _ fun i' _ => ?_
    split_ifs
    · exact measurable_one.indicator measurableSet_Ioc
    · exact measurable_const
  · rcases ball_indicator_zero_or_one g m i₀ kl linear_approximation_filter i j μ with h | h <;> simp [h]
  · unfold interval_sign_order
    refine Finset.sum_le_sum fun i' _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold interval_sign_order
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [if_neg (by omega)]

end ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12

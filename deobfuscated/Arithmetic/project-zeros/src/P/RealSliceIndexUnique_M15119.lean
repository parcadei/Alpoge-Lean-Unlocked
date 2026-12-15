module

public import P.PairedCoordinateIndices_M32793

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ExtendedRiemannHypothesis_1.ArithmeticDistributions

open BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def nonnegative_profile_sequence (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def polynomial_list_bounds_of_roots (E : BlowupSequenceOpenCover L) (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : BlowupSequenceOpenCover.PolynomialListBounds L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j)⌋₊

section Local

variable (E : BlowupSequenceOpenCover L)

theorem measure_scale_mul_exp_mem_slice (j : ℕ) : E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant ∈ E.real_slice j := by
  have hN := E.two_le_threshold
  have h2 : 2 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  have hmem : (j + 1) * E.N₁ - 2 ∈ E.eli_100 j := by
    rw [eli_100, Finset.mem_Ico, add_mul, one_mul]
    rw [add_mul, one_mul] at h2
    generalize j * E.N₁ = a at *
    omega
  refine Set.mem_iUnion₂.2 ⟨_, hmem, ?_⟩
  have ht : (((j + 1) * E.N₁ - 2 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 2 := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have htop : E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant =
      E.g.β * Real.exp (((j : ℝ) * E.N₁ + E.N₁ - 2 + 1) * E.g.η) := by
    simp only [measure_scale_2, arithmetic_measure_constant]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  show _ ∈ Set.Ioc _ _
  rw [htop, ht, Set.mem_Ioc]
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) E.g.beta_condition, le_rfl⟩
  nlinarith [E.g.inv_sq_pos]

theorem log_scaled_ratio_eq_sub {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.arithmetic_measure_constant := by
  have hβ := E.g.beta_condition
  have h1 : 0 < E.g.β * Real.exp (j * E.N₁ * E.g.η) := mul_pos hβ (Real.exp_pos _)
  simp only [measure_scale_2]
  rw [Real.log_div ha.ne' (mul_pos h1 (Real.exp_pos _)).ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

theorem le_measure_scale_mul_exp {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.real_slice j) :
    E.measure_scale_2 j < μ ∧ μ ≤ E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant := by
  obtain ⟨t, ht, hμt⟩ := Set.mem_iUnion₂.1 hμ
  rw [eli_100, Finset.mem_Ico] at ht
  have h2n : t + 2 ≤ (j + 1) * E.N₁ := by
    have := ht.2
    generalize (j + 1) * E.N₁ = a at this ⊢
    omega
  have h1 : ((j * E.N₁ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht.1
  have h2 : ((t + 2 : ℕ) : ℝ) ≤ ((j + 1) * E.N₁ : ℕ) := by exact_mod_cast h2n
  push_cast at h1 h2
  have hl : E.g.β * Real.exp (t * E.g.η) < μ := hμt.1
  have hr : μ ≤ E.g.β * Real.exp ((t + 1) * E.g.η) := hμt.2
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  constructor
  · refine lt_of_le_of_lt ?_ hl
    simp only [measure_scale_2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le
  · refine hr.trans ?_
    simp only [measure_scale_2, arithmetic_measure_constant]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem log_ratio_bounds_of_mem_slice {a₀ : ℝ} (ha : 0 < a₀) {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.real_slice j) :
    Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ Real.log (a₀ / μ) ∧
      Real.log (a₀ / μ) ≤ Real.log (a₀ / E.measure_scale_2 j) := by
  obtain ⟨h1, h2⟩ := ArithmeticDistributions.le_measure_scale_mul_exp E hμ
  have hl : 0 < E.measure_scale_2 j := mul_pos E.g.beta_condition (Real.exp_pos _)
  have hμ0 : 0 < μ := hl.trans h1
  exact ⟨Real.log_le_log (div_pos ha (hμ0.trans_le h2)) (div_le_div_of_nonneg_left ha.le hμ0 h2),
    Real.log_le_log (div_pos ha hμ0) (div_le_div_of_nonneg_left ha.le hl h1.le)⟩


theorem real_slice_index_unique_1 (j : ℕ) : E.real_slice j = Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) := by
  have hf : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
      E.g.inv_sq_pos.le)) E.g.beta_condition.le
  have key := hf.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have e1 : E.real_slice j = ⋃ i ∈ Set.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1),
      Set.Ioc ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) i)
        ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) (Order.succ i)) := by
    ext μ
    simp [real_slice, eli_100, com_125.FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Order.succ_eq_add_one]
  have h1 : 1 ≤ (j + 1) * E.N₁ :=
    le_trans (by norm_num) (le_trans E.two_le_threshold (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)))
  have c2 : (((j + 1) * E.N₁ - 1 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e1, key]
  simp only [measure_scale_2, arithmetic_measure_constant, c2, Nat.cast_mul]
  congr 1
  rw [mul_assoc E.g.β, ← Real.exp_add]
  congr 2
  ring

theorem measurable_set_real_slice (j : ℕ) : MeasurableSet (E.real_slice j) := by
  rw [real_slice_index_unique_1]; exact measurableSet_Ioc

theorem measure_scale_mono_2 {i j : ℕ} (h : i ≤ j) : E.measure_scale_2 i ≤ E.measure_scale_2 j :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg _)) E.g.inv_sq_pos.le)) E.g.beta_condition.le

theorem real_slice_index_unique {j j' : ℕ} {μ : ℝ} (h1 : μ ∈ E.real_slice j) (h2 : μ ∈ E.real_slice j') : j = j' := by
  rw [real_slice_index_unique_1] at h1 h2
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have key : ∀ i i', i < i' → E.measure_scale_2 i * Real.exp E.arithmetic_measure_constant < E.measure_scale_2 i' := by
    intro i i' hii
    have : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast hii
    simp only [measure_scale_2, arithmetic_measure_constant]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (h2.1.trans_le h1.2) (not_lt.2 (key j j' h).le)
  · exact h
  · exact absurd (h1.1.trans_le h2.2) (not_lt.2 (key j' j h).le)

theorem real_slice_subset_interval {j : ℕ} (hj : j < E.preserves_product_and_polynomial) : E.real_slice j ⊆ Set.Ioc E.g.β (E.measure_scale_2 E.preserves_product_and_polynomial) := by
  rw [real_slice_index_unique_1]
  intro μ hμ
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have h_loc_17870 : (j : ℝ) + 1 ≤ E.preserves_product_and_polynomial := by exact_mod_cast hj
  constructor
  · refine lt_of_le_of_lt ?_ hμ.1
    simp only [measure_scale_2]
    exact le_mul_of_one_le_right hβ.le
      (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hN) hη.le))
  · refine hμ.2.trans ?_
    simp only [measure_scale_2, arithmetic_measure_constant]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h_loc_17870) hN) hη.le]

theorem log_div_measure_scale {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / E.measure_scale_2 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η := by
  simp only [measure_scale_2]
  rw [Real.log_div ha.ne' (mul_pos E.g.beta_condition (Real.exp_pos _)).ne',
    Real.log_mul E.g.beta_condition.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem log_slice_overlap_unique {a₀ : ℝ} (ha : 0 < a₀) {j j' : ℕ} {v : ℝ}
    (h1 : Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ≤ v) (h2 : v ≤ Real.log (a₀ / E.measure_scale_2 j))
    (h_loc_21736 : Real.log (a₀ / (E.measure_scale_2 j' * Real.exp E.arithmetic_measure_constant)) ≤ v) (h2' : v ≤ Real.log (a₀ / E.measure_scale_2 j')) :
    j = j' := by
  rw [ArithmeticDistributions.log_scaled_ratio_eq_sub E ha] at h1 h_loc_21736
  rw [ArithmeticDistributions.log_div_measure_scale E ha] at h2 h2'
  have hη := E.g.inv_sq_pos
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hL : E.arithmetic_measure_constant = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  · exact h
  · exfalso
    have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]

theorem log_slice_dichotomy {a₀ : ℝ} (ha : 0 < a₀) {s : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') {j : ℕ}
    (wed_100 : ∀ v ∈ s, v < Real.log (a₀ / (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)) ∨ Real.log (a₀ / E.measure_scale_2 j) < v)
    {μ : ℝ} (hμ : μ ∈ E.real_slice j) :
    ∀ μ' ∈ E.real_slice j, f (Real.log (a₀ / μ')) = f (Real.log (a₀ / μ)) := by
  intro μ' hμ'
  have vector_submodule_of_matrix := ArithmeticDistributions.log_ratio_bounds_of_mem_slice E ha hμ
  have differential_field_condition_11 := ArithmeticDistributions.log_ratio_bounds_of_mem_slice E ha hμ'
  apply hf
  intro v hvs
  rcases wed_100 v hvs with h1 | h1
  · exact Or.inl (lt_min (by linarith [differential_field_condition_11.1]) (by linarith [vector_submodule_of_matrix.1]))
  · exact Or.inr (max_lt (by linarith [differential_field_condition_11.2]) (by linarith [vector_submodule_of_matrix.2]))

theorem slice_indicator_apply (f : PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {j₀ : ℕ} (degree_budget : j₀ < E.preserves_product_and_polynomial) {μ : ℝ}
    (hμ : μ ∈ E.real_slice j₀) : (E.exists_multiple_of_eigenvalue_mem f τ d μ : ℝ) = if d < f τ j₀ then 1 else 0 := by
  unfold exists_multiple_of_eigenvalue_mem
  rw [Finset.sum_eq_single j₀]
  · by_cases hd : d < f τ j₀ <;> simp [hd, Set.indicator_apply, hμ]
  · intro j _ eva_108
    have : μ ∉ E.real_slice j := fun h' => eva_108 (ArithmeticDistributions.real_slice_index_unique E h' hμ)
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, this]
  · intro h'
    exact absurd (Finset.mem_range.2 degree_budget) h'

theorem slice_indicator_eq_zero (f : PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {μ : ℝ}
    (hμ : ∀ j < E.preserves_product_and_polynomial, μ ∉ E.real_slice j) : (E.exists_multiple_of_eigenvalue_mem f τ d μ : ℝ) = 0 := by
  unfold exists_multiple_of_eigenvalue_mem
  rw [Finset.sum_eq_zero fun j hj => by
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, hμ j (Finset.mem_range.1 hj)]]
  simp

theorem sum_range_indicator_le (m M : ℕ) :
    ∑ d ∈ Finset.range m, (if (d : ℝ) < M then (1 : ℝ) else 0) ≤ M := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun d : ℕ => (d : ℝ) < M) ⊆ Finset.range M := by
    intro d hd
    exact Finset.mem_range.2 (by exact_mod_cast (Finset.mem_filter.1 hd).2)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range M).le

theorem bounded_integral_comparison {β X : ℝ} (hβ : 0 < β) {φ ψ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)))
    (hφ1 : ∀ μ, |φ μ| ≤ 1) (h_loc_9372 : ∀ μ, |ψ μ| ≤ 1) (hs : ∀ μ, φ μ ≠ 0 → β < μ ∧ μ ≤ X) :
    IntegrableOn (fun μ => φ μ * ψ μ / μ) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun μ => φ μ * ψ μ / μ) (volume.restrict (Set.Ioi 0)) :=
    ((hφ.aemeasurable.mul hψ.aemeasurable).div aemeasurable_id).aestronglyMeasurable
  have hG : Integrable ((Set.Ioc β X).indicator fun _ => 1 / β) (volume.restrict (Set.Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
  refine Integrable.mono' hG hm (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_)
  by_cases hz : φ μ = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hβ).le) _
  · obtain ⟨hl, hr⟩ := hs μ hz
    rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hl, hr⟩), Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hμ]
    calc |φ μ| * |ψ μ| / μ ≤ 1 / μ :=
          div_le_div_of_nonneg_right (by nlinarith [hφ1 μ, h_loc_9372 μ, abs_nonneg (φ μ), abs_nonneg (ψ μ)]) hμ.le
      _ ≤ 1 / β := one_div_le_one_div_of_le hβ hl.le

theorem integral_indicator_div_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ μ in Set.Ioi 0, (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ = Real.log (b / a) := by
  have e : (fun μ : ℝ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) =
      (Set.Ioc a b).indicator (fun μ => μ⁻¹) := by
    ext μ
    by_cases hμ : μ ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ, Pi.one_apply, one_mul, one_div]
    · rw [Set.indicator_apply, if_neg hμ, Set.indicator_apply, if_neg hμ, zero_mul, zero_div]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := by
    intro x hx
    exact ha.trans hx.1
  rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem integrable_on_indicator_div {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun μ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) (Set.Ioi 0) :=
  bounded_integral_comparison (X := b) ha (measurable_one.indicator measurableSet_Ioc).aestronglyMeasurable
    aestronglyMeasurable_const
    (fun μ => by by_cases hμ : μ ∈ Set.Ioc a b <;> simp [Set.indicator_apply, hμ])
    (fun μ => by simp)
    (fun μ eva_108 => by have := Set.mem_of_indicator_ne_zero eva_108; exact this)

theorem galois_weight_integral_comparison (m : ℕ) (a b : galois_weight_type L)
    (idempotent_1 : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * a τ d μ / μ) (Set.Ioi 0))
    (h_ne_zero_1195 : ∀ τ d, IntegrableOn (fun μ => (b τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0))
    (hab : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0)) :
    galois_weight_pairing_1 m a b = ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0, ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ := by
  unfold galois_weight_pairing_1 galois_weight_pairing_2 com_125.profile_comparison
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (fun μ => ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ) = fun μ =>
      ((a τ d μ : ℝ) * a τ d μ / μ + (b τ d μ : ℝ) * b τ d μ / μ) - 2 * ((a τ d μ : ℝ) * b τ d μ / μ) from
    funext fun μ => by ring]
  rw [integral_sub, integral_add, integral_const_mul]
  all_goals first
    | exact (idempotent_1 τ d).add (h_ne_zero_1195 τ d)
    | exact (hab τ d).const_mul 2
    | exact idempotent_1 τ d
    | exact h_ne_zero_1195 τ d

end Local

theorem coe_nonnegative_profile_sequence {a₀ : ℝ} {f : ℝ → ℝ} {d : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (nonnegative_profile_sequence a₀ f d μ : ℝ) = if (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0 := by
  unfold nonnegative_profile_sequence
  by_cases hd : (d : ℝ) < f (Real.log (a₀ / μ))
  · rw [if_pos ⟨hμ, hd⟩, if_pos hd, NNReal.coe_one]
  · rw [if_neg (fun h => hd h.2), if_neg hd, NNReal.coe_zero]

theorem slice_lower_bound_le_value {E : BlowupSequenceOpenCover L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.real_slice j) : (polynomial_list_bounds_of_roots E a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) := by
  unfold polynomial_list_bounds_of_roots
  have h0 : 0 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j) :=
    Real.sInf_nonneg (by rintro _ ⟨ν, _, rfl⟩; exact hf _ _)
  refine le_trans (Nat.floor_le h0) (csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩)
  rintro _ ⟨ν, _, rfl⟩
  exact hf _ _


theorem slice_indicator_of_constant {E : BlowupSequenceOpenCover L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (log_height_nat_cast_le_finrank_mul : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.real_slice j)
    (hc : ∀ μ' ∈ E.real_slice j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (polynomial_list_bounds_of_roots E a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) := by
  have h_loc_2541 : (fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j = {f τ (Real.log (a₀ / μ))} := by
    ext x
    constructor
    · rintro ⟨μ', hμ', rfl⟩
      exact hc μ' hμ'
    · rintro rfl
      exact ⟨μ, hμ, rfl⟩
  obtain ⟨m, hm⟩ := log_height_nat_cast_le_finrank_mul τ (Real.log (a₀ / μ))
  unfold polynomial_list_bounds_of_roots
  rw [h_loc_2541, csInf_singleton, hm, Nat.floor_natCast]

end ExtendedRiemannHypothesis_1.ArithmeticDistributions

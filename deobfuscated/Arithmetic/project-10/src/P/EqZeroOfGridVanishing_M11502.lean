module

public import P.IntegrableOnPositiveRay_M60512

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem theta_sum_eq_map {x y : Mri_100 L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) : theta_add_two_smul x y = x.exists_computable_theta_level.map fun s => (s, φ s) := by
  refine joint_measure_eq_of_upper_rectangles x y fun a b => ?_
  rw [map_measureReal_apply (measurable_id'.prodMk hφ) (measurableSet_Ici.prod measurableSet_Ici)]
  rcases h b with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨c, hs, e⟩
  · rw [e, inf_top_eq, ← measure_ici_eq_step]
    congr 1
    ext s
    simp [hs]
  · rw [e, inf_bot_eq, CompleteValuedLattice.val_bot, ← measureReal_empty (μ := x.exists_computable_theta_level)]
    congr 1
    ext s
    simp [hs]
  · rw [e, ← x.anti.map_sup, ← measure_ici_eq_step]
    congr 1
    ext s
    simp [hs]

def eq_zero_of_grid_vanishing (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_grid_vanishing (A δ : ℝ) : Measurable (eq_zero_of_grid_vanishing A δ) := by unfold eq_zero_of_grid_vanishing; fun_prop

theorem joint_measure_eq_map_rounding (x : Mri_100 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    theta_add_two_smul x ((x.modular_transition δ 0 hδ).prime_weight_bound_of_uniform_estimate A) = x.exists_computable_theta_level.map fun s => (s, eq_zero_of_grid_vanishing A δ s) := by
  refine theta_sum_eq_map (measurable_grid_vanishing A δ) fun b => ?_
  rw [truncated_filtration_step]
  split_ifs with h₁ h₂
  · exact .inl ⟨fun s => h₁.trans (le_max_left _ _), rfl⟩
  · refine .inr (.inr ⟨_, fun s => ?_, rfl⟩)
    rw [eq_zero_of_grid_vanishing, le_max_iff, or_iff_right h₁, le_min_iff, and_iff_right h₂, zero_add, sub_zero, ← div_le_iff₀' hδ,
      ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  · exact .inr (.inl ⟨fun s => max_lt (not_le.1 h₁) (min_lt_of_left_lt (not_le.1 h₂)), rfl⟩)

theorem abs_sub_round_le {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) : |s - eq_zero_of_grid_vanishing A δ s| ≤ δ + max (|s| - A) 0 := by
  have h₁ : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h₂ : s < δ * (⌊s / δ⌋ + 1) := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one _)
  have h₃ := le_max_left (|s| - A) 0
  have h₄ := le_max_right (|s| - A) 0
  have h₅ := le_abs_self s
  have h₆ := neg_le_abs s
  generalize max (|s| - A) 0 = m at *
  rw [eq_zero_of_grid_vanishing, abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem tendsto_integral_rounding_error_sq {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have mab_100 : ∀ (n : ℕ) s, |s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 := fun n s =>
    abs_sub_round_le n.cast_nonneg Nat.one_div_pos_of_nat s
  have habs : MemLp (fun s : ℝ => |s|) 2 μ := hμ.abs
  have bound : MemLp (fun s : ℝ => 1 + |s|) 2 μ := (memLp_const (1 : ℝ)).add habs
  have mea_102 : ∀ n : ℕ, Measurable fun s => (s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s) ^ 2 := fun n =>
    (measurable_id'.fun_sub (measurable_grid_vanishing n (1 / (n + 1)))).pow_const 2
  have dom : ∀ (n : ℕ) s, ‖(s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s) ^ 2‖ ≤ (1 + |s|) ^ 2 := fun n s => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((mab_100 n s).trans (add_le_add ?_ ?_)) 2
    · exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
    · exact max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg s)
  have point : ∀ s, Tendsto (fun n : ℕ => s - eq_zero_of_grid_vanishing n (1 / (n + 1)) s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have := mab_100 n s
    rwa [max_eq_right (sub_nonpos.2 hn), add_zero] at this
  have lim := tendsto_integral_of_dominated_convergence _ (fun n => (mea_102 n).aestronglyMeasurable)
    bound.integrable_sq (fun n => .of_forall (dom n)) (.of_forall fun s => (point s).pow 2)
  simpa using lim

theorem pairing_sq_eq_integral_rounding_error (x : Mri_100 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    filtration_pairing_1 x ((x.modular_transition δ 0 hδ).prime_weight_bound_of_uniform_estimate A) ^ 2 = ∫ s, (s - eq_zero_of_grid_vanishing A δ s) ^ 2 ∂x.exists_computable_theta_level := by
  rw [pairing_sq_eq_integral, joint_measure_eq_map_rounding, integral_map (measurable_id'.prodMk (measurable_grid_vanishing _ _)).aemeasurable
    (by fun_prop)]

theorem finite_range_rounded_step (x : Mri_100 L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.modular_transition δ 0 hδ).prime_weight_bound_of_uniform_estimate A).step).Finite := by
  refine (((finite_Icc ⌈(-A - 0) / δ⌉ ⌈(A - 0) / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [truncated_filtration_step]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - 0) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem exists_finite_step_approximation_1 (x : Mri_100 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : Mri_100 L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ filtration_pairing_1 x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_integral_rounding_error_sq (mem_lp_two_id x)).eventually_lt_const (pow_pos hε 2)).exists
  rw [← NNReal.coe_natCast n, ← pairing_sq_eq_integral_rounding_error x n (by positivity)] at hn
  refine ⟨_, finite_range_rounded_step x _ n, fun a => ?_, lt_of_pow_lt_pow_left₀ 2 hε.le hn⟩
  rw [truncated_filtration_step]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

end Ari_102.ContinuousMeasures

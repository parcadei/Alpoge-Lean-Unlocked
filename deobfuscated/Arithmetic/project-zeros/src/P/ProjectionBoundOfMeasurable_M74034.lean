module

public import P.LocalExponentSumSubCorrection_M52190
public import P.PairedIntegralsEqDiagonal_M44762

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteSetMass

open com_125

def ball_interval (g : FiniteSetWithZeroAndFinset) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem mem_grid_window_iff {g : FiniteSetWithZeroAndFinset} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i) :
    μ ∈ ball_interval g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at hμ
  unfold ball_interval
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem scale_interval_subset_union_cells (g : FiniteSetWithZeroAndFinset) (lo L : ℕ) :
    ball_interval g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.tendsto_centered_value_log k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold ball_interval at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold ball_interval at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases h_le_2484 : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, h_le_2484⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
      refine ⟨lt_of_not_ge h_le_2484, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem measurable_set_ball_range (g : FiniteSetWithZeroAndFinset) (lo hi : ℕ) : MeasurableSet (ball_interval g lo hi) := measurableSet_Ioc

theorem projection_bound_of_measurable {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    nonnegative_function_family_bound m (Cone.pri_103 m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.pri_103
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.pri_103
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.pri_103
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.pri_103
    rw [if_neg (by omega)]

theorem indicator_projection_le_one (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.pri_103 m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.pri_103
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem ball_indicator_projection_bound (g : FiniteSetWithZeroAndFinset) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.is_ball_bound (Cone.pri_103 m ((ball_interval g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.pri_103
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((mem_grid_window_iff hμ).2 h), Set.indicator_of_mem ((mem_grid_window_iff hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((mem_grid_window_iff hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((mem_grid_window_iff hμ').1 h'))]
    · rfl
  · unfold Cone.pri_103
    split_ifs
    · apply Set.indicator_of_notMem
      intro combine_arithmetic_bounds
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := scale_interval_subset_union_cells g lo L combine_arithmetic_bounds
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end ExtendedRiemannHypothesis_1.Filter.FiniteSetMass

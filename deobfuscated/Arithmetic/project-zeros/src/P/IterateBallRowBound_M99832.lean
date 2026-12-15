module

public import P.IntervalIndexUnique_M63071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem iterate_ball_row_bound {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter m k d n : ℕ} (hK : i₀ + linear_approximation_filter ≤ g.K) (hmn : m ≤ n)
    (entry_bound_and_exists_pullback : k + (d + 1) = m) {row : ℕ} (height_bihomogeneous_le : row ≤ k) :
    com_125.nonnegative_function_family_bound n (row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row) ∧ com_125.nonnegative_function_family_bound n (row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row) ∧
      g.is_ball_bound (row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row) ∧ g.is_ball_bound (row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row) := by
  classical
  obtain ⟨⟨htm, -, h_arg_4757, h_loc_7232⟩, ⟨htc, hto⟩, h_le_5982⟩ := row_error_le_profile (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := iterate_ball_row_bounds (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) entry_bound_and_exists_pullback height_bihomogeneous_le
  have h_loc_10447 := (ball_row_profile_dichotomy (kl := kl) (k := m) (row := row) hK hmn).2.2
  have h_le_3549 : ∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ ≤ 1 := fun j μ =>
    (h_le_5982 j μ).trans (by rcases h_loc_10447 j μ with h | h <;> simp [h])
  have height_linear_forms_le : ∀ j μ, iterate_ball_bound g i₀ kl linear_approximation_filter m d row (j + 1) μ = 1 → iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1 := by
    intro j μ h
    have h' := h_arg_4757 j μ
    rw [h] at h'
    exact le_antisymm (h_le_3549 j μ) h'
  refine ⟨⟨fun j => ?_, ⟨modular_error m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1
    · calc row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row (j + 1) μ ≤ modular_error m k := hbl _ _
        _ = row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) row j μ := by simp [row_weight, h1]
    · have h2 : iterate_ball_bound g i₀ kl linear_approximation_filter m d row (j + 1) μ ≠ 1 := fun h => h1 (height_linear_forms_le j μ h)
      simpa [row_weight, h1, h2] using h_arg_4757 j μ
  · funext μ
    simp [row_weight, h_loc_7232 j hj]
  · exact Measurable.ite (p := fun μ => iterate_ball_bound g i₀ kl linear_approximation_filter m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [row_profile]
    split_ifs <;> simp
  · by_cases h2 : iterate_ball_bound g i₀ kl linear_approximation_filter m d row (j + 1) μ = 1
    · simp [row_profile, h2, height_linear_forms_le j μ h2]
    · simp [row_profile, h2]
  · funext μ
    simp [row_profile, h_loc_7232 j hj]
  · simp only [row_weight]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [row_weight, hto j μ hμ]
  · simp only [row_profile]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [row_profile, hto j μ hμ]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum

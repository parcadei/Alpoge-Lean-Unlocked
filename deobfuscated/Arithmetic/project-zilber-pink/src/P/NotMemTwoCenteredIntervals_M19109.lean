module
public import P.UltrafilterGaloisBounds_M67883

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem not_mem_two_centered_intervals {g : FiniteSetWithZeroAndFinset} {i j : ℕ} (h : i < j) {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i)
    (hj : μ ∈ g.tendsto_centered_value_log j) : False := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
  have hij : (i : ℝ) + 1 ≤ j := by
    have := Nat.succ_le_of_lt h
    exact_mod_cast this
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hij g.inv_sq_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_condition.le
  linarith [hi.2, hj.1]

private theorem finite_ball_data_bound {g : FiniteSetWithZeroAndFinset} (T : ℝ) {a : ℕ → ℝ → ℝ≥0} (h : g.is_ball_bound a) :
    (finite_ball_data_1 g T).is_ball_bound a := by
  obtain ⟨h1, h2⟩ := h
  have hz : ∀ m μ i, g.K ≤ i → μ ∈ g.tendsto_centered_value_log i → a m μ = 0 := by
    intro m μ i hi hμ
    refine h2 m μ fun j hj h_loc_6509 => ?_
    exact not_mem_two_centered_intervals (lt_of_lt_of_le hj hi) h_loc_6509 hμ
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i ?_⟩
  · by_cases hK : i < g.K
    · exact h1 m i hK μ hμ μ' hμ'
    · rw [hz m μ i (not_lt.mp hK) hμ, hz m μ' i (not_lt.mp hK) hμ']
  · exact lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem geometric_transform_coordinate_bound (g : FiniteSetWithZeroAndFinset) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (PadicComplexValuation L))
    (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (h_loc_13610 : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : local_coordinate_family κ Ps n × (L ≃ₐ[ℚ] L)) :
    nonnegative_function_family_bound n (conjugate_weight_family g σ n iA is_term_binary_apply S i) ∧ (finite_ball_data_1 g T).is_ball_bound (conjugate_weight_family g σ n iA is_term_binary_apply S i) ∧
      ∀ m μ, conjugate_weight_family g σ n iA is_term_binary_apply S i m μ ≤ 1 := by
  have hgen : ∀ HomogeneousMonomialCircuit : ValuativeRankOneBounds g, (∀ k, HomogeneousMonomialCircuit.f k ≤ n) →
      nonnegative_function_family_bound n HomogeneousMonomialCircuit.concatenate_intervals ∧ (finite_ball_data_1 g T).is_ball_bound HomogeneousMonomialCircuit.concatenate_intervals ∧ ∀ m μ, HomogeneousMonomialCircuit.concatenate_intervals m μ ≤ 1 :=
    fun HomogeneousMonomialCircuit h => ⟨HomogeneousMonomialCircuit.concatenate_intervals_bound_1 h, finite_ball_data_bound T HomogeneousMonomialCircuit.interval_condition_of_affine_relation, HomogeneousMonomialCircuit.concatenate_intervals_le_one⟩
  obtain ⟨γ, τ'⟩ := i
  cases γ with
  | inl α =>
    simp only [conjugate_weight_family]
    refine hgen _ fun k => ?_
    simp only [conjugate_bound_family, FiniteSetWithZeroAndFinset.rank_one_bounds_of_indices]
    have h1 := h_loc_13610 α k
    rcases Nat.lt_or_ge k (iA α) with hk | hk
    · split_ifs <;> omega
    · have h2 := hbelow α k hk
      split_ifs <;> omega
  | inr x =>
    by_cases hσ : σ = 1
    · simp only [conjugate_weight_family, if_pos hσ]
      refine ⟨⟨fun _ => ?_, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
      exact measurable_const
    · simp only [conjugate_weight_family, if_neg hσ]
      refine hgen _ fun k => ?_
      obtain ⟨h1, h2, h3⟩ := truncated_transform_self_le g hσ n (iA x.2.1) (is_term_binary_apply x.2.1) (ball_index_bound g (iA x.2.1) (place_index x.1.1))
        (S x.2.1) (h_loc_13610 x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · rw [e1]; exact h1
      · by_cases e2 : τ' = 1
        · rw [e2]; exact h2.trans hn
        · rw [h3 τ' e2 e1]; exact Nat.zero_le n

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldMeasure_5

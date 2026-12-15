module

public import P.ProjectiveWeightedValue_M69870
public import P.UniformizationRowSum_M01645
public import P.PrimeWeightEstimateOfInjective_M86313
public import P.WeightDifferenceBound_M04597
public import P.DistinctCoordinateLevelBound_M31423

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime]

theorem distinct_index_bound_of_support (hW : pri_102) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, nonnegative_function_family_bound n ((Function.update (Function.update A α (A α - Cone.combined_scale_bound k (A α) (A γ))) γ
        (A γ + Cone.combined_scale_bound k (A α) (A γ))) β) := by
  have h_loc_18809 : Ari_102.Pri_101.ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ Ari_102.Pri_101.ima_100 p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (h_loc_18809 ▸ hsupp β m μ h)
  set t := Cone.combined_scale_bound k (A α) (A γ) with ht
  have h_loc_19031 : ∀ m μ, μ ∉ Ari_102.Pri_101.ima_100 p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.combined_scale_bound, hoff α m μ hμ, hoff γ m μ hμ]
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have pointed_extension_bound : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.combined_scale_bound, h]
      · have eva_108 : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [h_loc_18809] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [h_loc_18809] at hμ; linarith [hμ.1]
        simp only [ht, Cone.combined_scale_bound, eva_108, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [h_loc_19031 m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have h_loc_10054 : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have class_parameter_le_card_mul : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := pointed_extension_bound m μ
    have h2 := h_loc_10054 m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have h_loc_21593 : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := pointed_extension_bound m μ
    have h2 := h_loc_10054 (m + 1) μ
    have h3 := hchain m μ
    have h4 := h_loc_10054 m μ
    linarith
  have h_loc_16520 : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := pointed_extension_bound (m + 1) μ
    have h2 := h_loc_10054 (m + 1) μ
    have h3 := hchain m μ
    have h4 := h_loc_10054 m μ
    linarith
  have height_zero : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.combined_scale_bound, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : nonnegative_function_family_bound n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (class_parameter_le_card_mul (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (class_parameter_le_card_mul m μ)
      have := h_loc_21593 m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [height_zero m hm, (hA α).2.2.2 m hm]
      simp
  have aev_102 : nonnegative_function_family_bound n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((class_parameter_le_card_mul m μ).trans (hB m μ))⟩
    · intro m μ
      have := h_loc_16520 m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [height_zero m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases h_arg_3275 : β = γ
  · subst h_arg_3275
    simpa [Function.update_apply] using aev_102
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, h_arg_3275] using hsa
    · simpa [Function.update_apply, h_arg_3275, hβα] using hA β

theorem distinct_index_bound_of_nonneg (hW : pri_102) {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, nonnegative_function_family_bound n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ pair_indexed_matrix)
    (hac : ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (weight_difference_bound : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.subspace_comparison p n ((Function.update (Function.update A α (A α - Cone.combined_scale_bound k (A α) (A γ))) γ
        (A γ + Cone.combined_scale_bound k (A α) (A γ))) β) (A β)) ≤ 2 * pair_indexed_matrix * T := by
  exact distinct_coordinate_level_bound hW hT hn hA hαγ hk hhi hac weight_difference_bound hlo hlh

end com_125

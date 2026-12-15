module
public import P.MeasurableIntervalConcatenation_M46582

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace com_125
namespace LogarithmicIntegral_1

variable {A : ℕ} {φ : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ}

theorem two_interval_weight_bound (g : FiniteSetWithZeroAndFinset) {ψ : ℝ → ℝ} (h_measurable_40 : Measurable ψ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_loc_5323 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h_loc_18730 : P₁ ≤ Q₁) (h_loc_12682 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    {j₀ : ℝ} (degree_budget : 0 < j₀)
    (hsplit : ∀ μ, j₀ < μ → (ψ μ = 1 - φ μ ∧ ∀ α < A, μ < v α) ∨
      (ψ μ = 0 ∧ ∀ α < A, g.β * Real.exp (iA α * g.η) < μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
        (conjugate_projector_intertwining A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * g.η := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ α < A, ∀ μ, j₀ < μ →
      (conjugate_projector_intertwining A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤
        (conjugate_projector_intertwining A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0)) := by
    intro α hα μ hμ
    have hμ0 : 0 < μ := lt_trans degree_budget hμ
    have h_loc_16384 := sub_nonneg.2 (indicator_le_projector A α (φ μ))
    have height_bound_scaled_monomial : (0 : ℝ) ≤ if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0 := by
      split_ifs <;> norm_num
    have h_le_1486 : (0 : ℝ) ≤ if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0 := by split_ifs <;> norm_num
    rcases hsplit μ hμ with ⟨hψ, wed_100⟩ | ⟨hψ, h_loc_14416⟩
    · have hcomp := complementary_slices_add hα (φ μ)
      rw [hψ, show conjugate_projector_intertwining A (A - 1 - α) (1 - φ μ) = 1 - conjugate_projector_intertwining A α (φ μ) by linarith]
      have h1 := sq_sub_le_indicator_error (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then (1 : ℝ) else 0)
        (projector_weight_le_one A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp)
        (indicator_le_projector A α (φ μ))
      have h2 := abs_indicator_sub_le_boundary (hU α hα).1 (le_refl (v α)) (hI α hα μ hμ0) Iff.rfl
      have h3 : (if v α ≤ μ ∧ μ ≤ v α then (1 : ℝ) else 0) = 0 :=
        if_neg (fun h => by linarith [h.1, wed_100 α hα])
      have h4 : (1 - conjugate_projector_intertwining A α (φ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 =
          (conjugate_projector_intertwining A α (φ μ) - if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ v α then 1 else 0) ^ 2 := by
        by_cases hμU : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [if_pos hμU, if_neg (fun h => by linarith [h.1])]
          ring
        · rw [if_neg hμU, if_pos ⟨lt_of_not_ge hμU, (wed_100 α hα).le⟩]
          ring
      rw [h4]
      linarith
    · rw [hψ, projector_zero, if_neg (not_le.2 (h_loc_14416 α hα))]
      have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
      rw [h0]
      linarith
  refine le_trans (integral_interval_approximation_bound measurableSet_Ioi
    (fun α μ => (conjugate_projector_intertwining A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ)
    (fun α => ((((continuous_projector A (A - 1 - α)).measurable.comp h_measurable_40).sub
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).pow_const 2).div measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) (fun _ => 1) (fun _ => 1) hP₁ hP₂ h_loc_18730 h_loc_12682
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun _ _ => ⟨one_pos, le_rfl⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt (lt_trans degree_budget hμ))) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans degree_budget hμ
    refine ratio_le_interval_indicator_sum hμ' ?_ rfl
    linarith [exists_ad_nilpotent_eigenvector_of_row_pairings α hα μ hμ, projector_sub_indicator_le hx h_loc_5323 hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := lt_trans degree_budget hμ
    calc ∑ α ∈ Finset.range A,
          (conjugate_projector_intertwining A (A - 1 - α) (ψ μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((conjugate_projector_intertwining A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (exists_ad_nilpotent_eigenvector_of_row_pairings α (Finset.mem_range.1 hα) μ hμ) hμ'.le
      _ = (∑ α ∈ Finset.range A, (conjugate_projector_intertwining A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if (1 : ℝ) ≤ μ ∧ μ ≤ 1 then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [bilinear_average_difference (A := A) hx h_loc_5323 hμ']) hμ'.le
      _ = _ := by
          rw [indicator_transform_eq_moved_eval, indicator_transform_eq_moved_eval, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [indicator_transform_eq_moved_eval, indicator_transform_eq_moved_eval, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log 1 - Real.log 1)) ≤ ∑ α ∈ Finset.range A, g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_abs_sub_neg_le (hu α hα') (by have := g.beta_condition; positivity) (hU α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

end LogarithmicIntegral_1
end com_125

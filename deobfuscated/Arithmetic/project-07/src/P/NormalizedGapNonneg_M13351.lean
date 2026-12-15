module
public import P.LogNormCondition_M55717

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.finite_feature_condition

namespace log_norm_condition

variable {W A I : Type} [Fintype W] (wt : W → ℝ) (L : A → I → W → ℝ) (μ : I → W → ℝ) (c R : A → W → ℝ)
  (m : A → ℝ)


def local_weight (a : A) (i : I) (w : W) : ℝ := (R a w - c a w) / m a - (L a i w - μ i w)

omit [Fintype W] in
theorem normalized_gap_nonneg {a : A} {i : I} {w : W} (hm : 0 < m a) (h : c a w + m a * (L a i w - μ i w) ≤ R a w) :
    0 ≤ local_weight L μ c R m a i w := by
  unfold local_weight
  rw [sub_nonneg, le_div_iff₀ hm]
  linarith [mul_comm (m a) (L a i w - μ i w)]

theorem weighted_sum_eq_div_add (a : A) (i : I) (hc : ∑ w, wt w * c a w = 0) (hL : ∑ w, wt w * L a i w = 0) :
    ∑ w, wt w * local_weight L μ c R m a i w = (∑ w, wt w * R a w) / m a + ∑ w, wt w * μ i w := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w, wt w * local_weight L μ c R m a i w =
      (m a)⁻¹ * (wt w * R a w) - (m a)⁻¹ * (wt w * c a w) - wt w * L a i w + wt w * μ i w := by
    intro w
    unfold local_weight
    ring
  rw [Finset.sum_congr rfl (fun w _ => exists_ad_nilpotent_eigenvector_of_row_pairings w)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hc, hL]
  ring

end log_norm_condition

open log_norm_condition in
theorem log_norm_estimate : log_norm_condition := by
  intro W A I _ _ _ wt L μ c R m hwt hm hc hL h a a₀ i o
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w) ≤
      wt w * local_weight L μ c R m a o w + wt w * local_weight L μ c R m a₀ i w := by
    intro w
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hwt w)
    have h1 := normalized_gap_nonneg L μ c R m (hm a) (h a o w)
    have h2 := normalized_gap_nonneg L μ c R m (hm a₀) (h a₀ i w)
    have h3 := normalized_gap_nonneg L μ c R m (hm a) (h a i w)
    have h4 := normalized_gap_nonneg L μ c R m (hm a₀) (h a₀ o w)
    refine max_le (add_nonneg h1 h2) ?_
    unfold local_weight at h1 h2 h3 h4 ⊢
    linarith
  calc ∑ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w)
      ≤ ∑ w, (wt w * local_weight L μ c R m a o w + wt w * local_weight L μ c R m a₀ i w) :=
        Finset.sum_le_sum fun w _ => exists_ad_nilpotent_eigenvector_of_row_pairings w
    _ = (∑ w, wt w * R a w) / m a + (∑ w, wt w * R a₀ w) / m a₀ + ∑ w, wt w * μ i w +
          ∑ w, wt w * μ o w := by
        rw [Finset.sum_add_distrib, weighted_sum_eq_div_add wt L μ c R m a o (hc a) (hL a o),
          weighted_sum_eq_div_add wt L μ c R m a₀ i (hc a₀) (hL a₀ i)]
        ring

end w_arith.tower_pairing_criterion.finite_feature_condition

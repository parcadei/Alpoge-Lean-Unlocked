import P.FiniteZeroSetOnLine_M24936

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem analytic_differential_identity_2 : analytic_differential_condition_50 := by
  intro sh lm n X _ U ι _ f m h_loc_13854 r b hU hf hr hb ξ
  have h₀ := hb h_loc_13854 (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => hyperbolic_bound_nonneg _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [fiber_empty_of_discriminant_zero hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - h_loc_13854‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - h_loc_13854‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have height_comparison_of_auxiliary_hypotheses : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - h_loc_13854) with wed_100
  have h_loc_21870 : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [wed_100, norm_smul, norm_inv, height_comparison_of_auxiliary_hypotheses, ht]
    field_simp
  have combine_arithmetic_bounds : ∀ s : ℂ, ‖s‖ ≤ 1 → h_loc_13854 + s • v ∈ closedBall h_loc_13854 r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, h_loc_21870]
    exact mul_le_of_le_one_left hr.le hs
  have he : h_loc_13854 + (t : ℂ) • v = ξ := by rw [wed_100, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := AnalyticDifferentiation_2.finite_zero_set_on_line h₀.1 v
  obtain ⟨C, hC⟩ := AnalyticDifferentiation_2.fiber_norm_le_polynomial_growth sh hU hf h_loc_13854 v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.exists_nearby_value_with_bounded_finset (h_loc_13854 + s • v), sq_le_sum_norm_pow_sq f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (combine_arithmetic_bounds s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => AnalyticDifferentiation_2.exists_analytic_fiber_sum sh hU (fun i => (hf i).1) h_loc_13854 v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (combine_arithmetic_bounds s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (height_comparison_of_auxiliary_hypotheses.symm ▸ ht₁)
  rwa [he, height_comparison_of_auxiliary_hypotheses, ← max_eq_right ht₁] at key

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

module

public import P.GenericPointDegreeComparison_M86723

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.PrimeAverages_3

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem measurable_of_compatible_reduction {η' : ℝ} {f : ℝ → ℝ} (hf : compatible_reduction_step η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem interval_integrable_mul_exp_neg {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (h_ne_zero_1195 : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (h_ne_zero_1195 u) (abs_nonneg _) hB

theorem compatible_reduction_bound (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, compatible_reduction_step η' (f τ)) (hf' : ∀ τ, compatible_reduction_step η' (f' τ)) (hg : ∀ τ, compatible_reduction_step η' (g τ))
    (hg' : ∀ τ, compatible_reduction_step η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (h_arg_11853 : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (h_le_7494 : ∀ τ u, |g' τ u| ≤ B) :
    shifted_correlation sh K₀ Z U (f + f') (g + g') =
      shifted_correlation sh K₀ Z U f g + shifted_correlation sh K₀ Z U f g' + shifted_correlation sh K₀ Z U f' g +
        shifted_correlation sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have matrix_coordinate_polynomial_of_nondegenerate : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (measurable_of_compatible_reduction (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (measurable_of_compatible_reduction (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have scaled_observable_preserves_invariant_tensors := measurable_of_compatible_reduction (hg (c ^ j * τ))
    have exists_ordered_matrix_weights := measurable_of_compatible_reduction (hg' (c ^ j * τ))
    have ist_101 := interval_integrable_mul_exp_neg U matrix_coordinate_polynomial_of_nondegenerate scaled_observable_preserves_invariant_tensors (fun u => hfb τ _) (hgb _)
    have ite_101 := interval_integrable_mul_exp_neg U matrix_coordinate_polynomial_of_nondegenerate exists_ordered_matrix_weights (fun u => hfb τ _) (h_le_7494 _)
    have ite_102 := interval_integrable_mul_exp_neg U mf' scaled_observable_preserves_invariant_tensors (fun u => h_arg_11853 τ _) (hgb _)
    have fou_104 := interval_integrable_mul_exp_neg U mf' exists_ordered_matrix_weights (fun u => h_arg_11853 τ _) (h_le_7494 _)
    rw [← intervalIntegral.integral_add ist_101 ite_101, ← intervalIntegral.integral_add (ist_101.add ite_101) ite_102,
      ← intervalIntegral.integral_add ((ist_101.add ite_101).add ite_102) fou_104]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold shifted_correlation
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end ExtendedRiemannHypothesis_1.PrimeAverages_3

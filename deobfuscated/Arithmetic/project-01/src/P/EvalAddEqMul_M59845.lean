import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

namespace MatrixSubmoduleGeometry
open Matrix Complex

private lemma eval_add_eq_mul (a b : ℝ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := by
  simp only [eval_product_coeff_relation, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma adjoint_separator_add_left_2 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    exists_integral_adjoint_separator E (x + y) z = exists_integral_adjoint_separator E x z + exists_integral_adjoint_separator E y z := by
  simp [exists_integral_adjoint_separator, add_dotProduct]

private lemma separator_triangle_inequality {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    exists_integral_adjoint_separator E x (y + z) = exists_integral_adjoint_separator E x y + exists_integral_adjoint_separator E x z := by
  simp [exists_integral_adjoint_separator, mulVec_add, dotProduct_add]

private lemma continuous_adjoint_separator {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => exists_integral_adjoint_separator E y p := by
  unfold exists_integral_adjoint_separator
  fun_prop

private lemma continuous_eval_product_coeff_relation : Continuous eval_product_coeff_relation := by
  unfold eval_product_coeff_relation
  fun_prop

private lemma period_uniformization_comp {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : PeriodUniformization E y (PeriodUniformization E z f) = eval_product_coeff_relation (exists_integral_adjoint_separator E z y / 2) • PeriodUniformization E (y + z) f := by
  funext p
  simp only [PeriodUniformization, Pi.smul_apply, smul_eq_mul, separator_triangle_inequality, adjoint_separator_add_left_2]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← eval_add_eq_mul, ← eval_add_eq_mul]
  congr 2
  ring

private lemma differentiable_period_uniformization {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : DifferentiablePointGerm E J f) : DifferentiablePointGerm E J (PeriodUniformization E y f) where
  cont := by
    have h1 := (continuous_eval_product_coeff_relation.comp ((continuous_adjoint_separator E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  exists_uniform_residue_bound q w := by
    rw [period_uniformization_comp]
    have h := (hf.exists_uniform_residue_bound (q + y) w).const_mul (eval_product_coeff_relation (exists_integral_adjoint_separator E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma differentiable_germ_linear_combination_3 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, DifferentiablePointGerm E J (f i)) : DifferentiablePointGerm E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  exists_uniform_residue_bound q w := by
    have h : (fun t : ℂ => PeriodUniformization E q (fun p => ∑ i, ξ i * f i p) (exists_uniform_bound_of_small_sq_integral J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (PeriodUniformization E q (f i) (exists_uniform_bound_of_small_sq_integral J t w) * exp ((Real.pi * ‖t‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [PeriodUniformization, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).exists_uniform_residue_bound q w).const_mul _

theorem uniform_lie_comparison_holds : uniform_lie_comparison := by
  intro ι _ _ E J
  exact ⟨period_uniformization_comp E, fun y f hf => differentiable_period_uniformization E J y f hf, fun r ξ f hf => differentiable_germ_linear_combination_3 E J r ξ f hf⟩

end MatrixSubmoduleGeometry

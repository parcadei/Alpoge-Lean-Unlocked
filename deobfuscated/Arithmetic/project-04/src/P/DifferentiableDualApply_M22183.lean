import P.ExistsDiscriminantPowerBound_M20283
import P.EvalOfNonvanishingOnFiber_M94120

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialMeasure_4

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : BoundaryClosedFlags X n} {W : Fin r → X → ℂ}

private theorem differentiable_dual_apply (hW : ∀ i, U.is_differentiable_function (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.is_differentiable_function fun x => l fun i => W i x := by
  refine differentiable_congr_on (differentiable_function_sum (s := Finset.univ) fun i _ =>
    admissible_mul_discriminant (hW i) (boundary_condition_const (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem exists_dual_norm_bound (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(exists_bounded_radical_certificate v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_sq_le_coordinate_bound v)) (norm_nonneg _)

private theorem exists_auxiliary_polynomial_off_zero (sh : extend_family_off_zero_locus) (li : Liouville) (hU : U.radial_contraction_condition)
    (hW : ∀ i, U.is_differentiable_function (W i)) (h : ∀ x ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq W x) {ξ : Space_1 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(sq_le_sum_norm_pow_sq W x) := by
  have : Finite (U.exists_nearby_value_with_bounded_finset ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.exists_nearby_value_with_bounded_finset ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((radical_bound_eq_zero_iff _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := eval_of_nonvanishing_on_fiber sh li hU (differentiable_dual_apply hW l)
  obtain ⟨K, -, hK⟩ := exists_dual_norm_bound l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end PolynomialMeasure_4

open PolynomialMeasure_4 in
theorem analytic_differentiability_estimate : analytic_differential_condition_5 := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := exists_discriminant_power_bound U (g := fun x => √(sq_le_sum_norm_pow_sq W x))
    fun ξ hξ => exists_auxiliary_polynomial_off_zero sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : tangent_minor_cross_identity U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * sq_le_sum_norm_pow_sq W x := by
    have := pow_le_pow_left₀ (pow_nonneg (shifted_ratio_nonneg _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (discriminant_weighted_bound _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

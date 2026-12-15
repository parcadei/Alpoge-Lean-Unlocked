import Mathlib
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

open Complex Metric Polynomial

theorem eval_add_eq_mul (u v : ℂ) : EllipticFunctionArithmetic.eval_product_coeff_relation (u + v) = EllipticFunctionArithmetic.eval_product_coeff_relation u * EllipticFunctionArithmetic.eval_product_coeff_relation v := by
  unfold EllipticFunctionArithmetic.eval_product_coeff_relation
  rw [mul_add, Complex.exp_add]

theorem product_coeff_relation_nat_mul (k : ℕ) (v : ℂ) : EllipticFunctionArithmetic.eval_product_coeff_relation ((k : ℂ) * v) = EllipticFunctionArithmetic.eval_product_coeff_relation v ^ k := by
  unfold EllipticFunctionArithmetic.eval_product_coeff_relation
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem elliptic_coefficient_relation_periodic (u : ℂ) (m : ℕ) : EllipticFunctionArithmetic.eval_product_coeff_relation (u + m) = EllipticFunctionArithmetic.eval_product_coeff_relation u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, EllipticFunctionArithmetic.product_relation_period_one, ih]

theorem place_parameter_mem_unit_ball {u : ℂ} (hu : u ∈ EllipticFunctionArithmetic.matrix_point_compatibility) : EllipticFunctionArithmetic.eval_product_coeff_relation u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, EllipticFunctionArithmetic.norm_q_param_1]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem differentiable_product_coeff_relation : Differentiable ℂ EllipticFunctionArithmetic.eval_product_coeff_relation := by
  unfold EllipticFunctionArithmetic.eval_product_coeff_relation
  fun_prop

theorem infinite_range_imaginary_samples : (Set.range (fun m : ℕ => EllipticFunctionArithmetic.eval_product_coeff_relation (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [EllipticFunctionArithmetic.norm_q_param_1] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem coeff_eq_zero_of_infinite_roots {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have exi_115 : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, exi_115]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

namespace EllipticFunctionArithmetic.A

open EllipticFunctionArithmetic.A.PolynomialDifferentiation_3

theorem elliptic_family_criterion : EllipticFunctionArithmetic.A.differential_span_condition_1 := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine coeff_eq_zero_of_infinite_roots (fun i => φ i (EllipticFunctionArithmetic.eval_product_coeff_relation u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [elliptic_coefficient_relation_periodic] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end EllipticFunctionArithmetic.A

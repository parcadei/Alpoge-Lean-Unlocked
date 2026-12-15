import P.DifferentiablePointGermMul_M79214

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {n : ℕ}

def tangent_minor_cross_identity (Δ : MvPolynomial (Fin n) ℂ) (ξ : Space_1 n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + exists_bounded_radical_certificate ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : Space_1 n)

theorem shifted_ratio_nonneg : 0 ≤ tangent_minor_cross_identity Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (one_add_radical_bound_pos ξ) _).le

theorem minor_pos_iff_eval_ne_zero : 0 < tangent_minor_cross_identity Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [tangent_minor_cross_identity, div_pos_iff_of_pos_right (pow_pos (one_add_radical_bound_pos ξ) _), norm_pos_iff]

theorem discriminant_factor_le_norm : tangent_minor_cross_identity Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_one_add_radical_bound ξ))

theorem norm_eval_eq_normalized_mul : ‖MvPolynomial.eval ξ Δ‖ = tangent_minor_cross_identity Δ ξ * (1 + exists_bounded_radical_certificate ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (one_add_radical_bound_pos ξ) _).ne').symm

theorem discriminant_weighted_bound (a : ℕ) (t C : ℝ) : tangent_minor_cross_identity Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + exists_bounded_radical_certificate ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [tangent_minor_cross_identity, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (one_add_radical_bound_pos ξ) _)]

theorem exists_uniform_weighted_radical_bound : ∃ K ≥ (1 : ℝ), ∀ ξ, tangent_minor_cross_identity Δ ξ * (1 + exists_bounded_radical_certificate ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := exists_polynomial_norm_bound Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [norm_eval_eq_normalized_mul, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (one_add_radical_bound_pos ξ) _)

theorem exists_uniform_normalized_eval_bound : ∃ K ≥ (1 : ℝ), ∀ ξ, tangent_minor_cross_identity Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_uniform_weighted_radical_bound Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (shifted_ratio_nonneg Δ ξ) (one_le_one_add_radical_bound ξ)).trans (h ξ)⟩

theorem exists_minor_pow_bound {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, tangent_minor_cross_identity Δ ξ ^ b ≤ K * tangent_minor_cross_identity Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := exists_uniform_normalized_eval_bound Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (shifted_ratio_nonneg Δ ξ) (h ξ) c) (pow_nonneg (shifted_ratio_nonneg Δ ξ) a)

end Polynomial

variable {X : Type} {U : BoundaryClosedFlags X n}

theorem log_norm_cross_identity {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (tangent_minor_cross_identity U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [tangent_minor_cross_identity, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (one_add_radical_bound_pos _) _).ne', Real.log_pow, BoundaryClosedFlags.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem differentiable_of_weighted_bound {f : X → ℂ} (hf : U.DifferentiablePointGerm f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.is_differentiable_function f :=
  ⟨hf, a, C, fun x hx => (discriminant_weighted_bound _ _ _ _ _).1 (h x hx)⟩

theorem exists_uniform_weighted_bound {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.is_differentiable_function (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := coordinate_weighted_bound h
  exact ⟨a, C, hC, fun i x hx => (discriminant_weighted_bound _ _ _ _ _).2 (hb i x hx)⟩

theorem exists_power_le_mul_norm_sq (fl : chart_polynomial_power_bound) (hU : U.radial_contraction_condition) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.is_differentiable_function (W i)) (h : ∀ x ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a ≤ C * sq_le_sum_norm_pow_sq W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : tangent_minor_cross_identity U.Δ (U.p x) ^ a * 1 ≤ C * sq_le_sum_norm_pow_sq W x := by
    rw [discriminant_weighted_bound, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

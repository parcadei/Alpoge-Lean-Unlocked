import P.TangentMinorCrossIdentity_M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialMeasure_4

private def weighted_growth_ideal {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := exists_minor_pow_bound U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := exists_minor_pow_bound U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (shifted_ratio_nonneg U.Δ (U.p x)) (a + a')
    calc _ ≤ tangent_minor_cross_identity U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * tangent_minor_cross_identity U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := exists_polynomial_norm_bound P
    obtain ⟨K, hK, k⟩ := exists_uniform_weighted_radical_bound U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := shifted_ratio_nonneg U.Δ (U.p x)
    have h₁ := (one_add_radical_bound_pos (U.p x)).le
    calc _ = tangent_minor_cross_identity U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ tangent_minor_cross_identity U.Δ (U.p x) ^ P.totalDegree * (B * (1 + exists_bounded_radical_certificate (U.p x)) ^ P.totalDegree) *
          (tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (tangent_minor_cross_identity U.Δ (U.p x) * (1 + exists_bounded_radical_certificate (U.p x))) ^ P.totalDegree *
          (tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem exists_discriminant_power_bound {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, tangent_minor_cross_identity U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (weighted_growth_ideal U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra eva_108
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ eva_108
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := shifted_ratio_nonneg U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact discriminant_factor_le_norm _ _

end PolynomialMeasure_4

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

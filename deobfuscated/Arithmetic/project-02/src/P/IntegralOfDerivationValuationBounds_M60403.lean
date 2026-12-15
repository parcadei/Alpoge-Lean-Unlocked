import P.IntegralFrameRootEstimate_M87253
import P.ExistsContinuousRootBranch_M84818
import P.FinrankSpanAevalLe_M48703

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : GaloisEquivariantPlaneData k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem exists_polynomial_norm_bound (Q : MvPolynomial (Fin 1) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + Hyperbolic_1.exists_bounded_radical_certificate ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 : ‖ξ 0‖ ≤ 1 + Hyperbolic_1.exists_bounded_radical_certificate ξ := by
    rw [Hyperbolic_1.exists_bounded_radical_certificate, Fin.sum_univ_one]
    nlinarith [sq_nonneg (‖ξ 0‖ - 1)]
  have h1 : 1 ≤ 1 + Hyperbolic_1.exists_bounded_radical_certificate ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_mul, Fin.prod_univ_one, norm_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h0 _).trans ?_) (norm_nonneg _)
  exact pow_le_pow_right₀ h1 ((MvPolynomial.monomial_le_degreeOf 0 hm).trans (MvPolynomial.degreeOf_le_totalDegree Q 0))

theorem AnalyticGroupCoordinatesAtOne.integral_of_derivation_valuation_bounds (H : AnalyticGroupCoordinatesAtOne φ f b u x) (Δ : MvPolynomial (Fin 1) ℂ) (y : B) :
    (exists_bounded_integer_arrays u Δ).DifferentiablePointGerm fun z => x z y := by
  intro O σ hσ
  obtain ⟨N, hN, hP⟩ := H.monic_specialization_bound
  obtain ⟨P, hP⟩ := hP y
  have hc : ∀ ξ ∈ O, σ ξ ∈ u.has_100 univ := fun ξ hξ => (hσ.2.2 ξ hξ).1
  have h1 : ∀ ξ ∈ O, (σ ξ).1 = ξ 0 := fun ξ hξ => congrFun (hσ.2.2 ξ hξ).2 0
  have hp : ∀ q : ℂ[X], DifferentiableOn ℂ (fun ξ : Hyperbolic_1.Space_1 1 => q.eval (ξ 0)) O := fun q =>
    (q.differentiable.comp (differentiable_apply 0)).differentiableOn
  have hN' : ∀ ξ ∈ O, N.eval (ξ 0) ≠ 0 := fun ξ hξ => h1 ξ hξ ▸ hN _ (hc ξ hξ).2.1
  refine ((DifferentiableOn.fun_sum (u := Finset.univ) fun (i : Fin k) _ =>
    (hp (P i)).mul ((differentiable_germ_snd u Δ O σ hσ).pow (i : ℕ))).mul ((hp N).inv hN')).congr fun ξ hξ => ?_
  have := hP _ (hc ξ hξ)
  rw [h1 ξ hξ] at this
  exact (eq_mul_inv_iff_mul_eq₀ (hN' ξ hξ)).2 ((mul_comm _ _).trans this)

theorem AnalyticGroupCoordinatesAtOne.plane_parametrization_of_vanishing (H : AnalyticGroupCoordinatesAtOne φ f b u x) (Δ : MvPolynomial (Fin 1) ℂ) (y : B) :
    plane_parametrization_condition u Δ fun z => x z y := by
  obtain ⟨C, N, hC, hy⟩ := H.basis.finrank_span_aeval_le y
  obtain ⟨C', hC', hΔ⟩ := exists_polynomial_norm_bound Δ
  have hz : ∀ z ∈ u.has_100 univ, ‖x z y‖ ≤ C * (1 + ‖z.1‖ ^ 2) ^ N := fun z hz => (H.point z hz).1 ▸ hy (x z)
  refine ⟨⟨H.integral_of_derivation_valuation_bounds Δ y, N, C' ^ N * C, fun z hz' => ?_⟩, fun β => ⟨1, one_pos, C * (1 + (‖β‖ + 1) ^ 2) ^ N, ?_⟩⟩
  · have h1 := hΔ fun _ => z.1
    have h2 := hz z hz'
    change ‖MvPolynomial.eval (fun _ => z.1) Δ‖ ^ N * ‖x z y‖ ≤
      C' ^ N * C * (1 + Hyperbolic_1.exists_bounded_radical_certificate fun _ : Fin 1 => z.1) ^ (N * (Δ.totalDegree + 1))
    rw [Hyperbolic_1.exists_bounded_radical_certificate, Fin.sum_univ_one] at h1 ⊢
    calc _ ≤ (C' * (1 + ‖z.1‖ ^ 2) ^ Δ.totalDegree) ^ N * (C * (1 + ‖z.1‖ ^ 2) ^ N) := by gcongr
      _ = _ := by ring
  · intro z hz'
    have h1 : ‖z.1‖ ≤ ‖β‖ + 1 := norm_le_of_mem_closedBall (ball_subset_closedBall hz'.1)
    refine (hz z ⟨trivial, hz'.2⟩).trans ?_
    gcongr

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

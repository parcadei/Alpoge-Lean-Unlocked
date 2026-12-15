import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.FiniteSetMeasure_3

variable {N n : ℕ}

theorem trace_denominator_estimate {C : Cone N n} {T : ℝ} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N}
    {L : ℂ → Fin (n + 1) → Space_1 N} (h : C.analytic_frame_condition T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 ≤ N * T * ‖X z‖ := by
  have h_loc_16134 := (h.1 z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at h_loc_16134
  have h_lt_325 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (h.2.2.2.2.1 z hz)
  have key : (1 : ℝ) ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
    calc (1 : ℝ) = ‖∑ i, L z 0 i * X z i‖ := by
          rw [show (∑ i, L z 0 i * X z i) = L z 0 ⬝ᵥ X z from rfl, h_loc_16134]; simp
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ = ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by simp
  calc (1 : ℝ) ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := key
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul ((norm_le_pi_norm _ i).trans h_lt_325) (norm_le_pi_norm _ i) (norm_nonneg _)
          ((norm_nonneg _).trans h_lt_325)
    _ = N * T * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem one_le_scaled_radical {C : Cone N n} {T : ℝ} {X : ℂ → Space_1 N} {B : ℂ → Fin n → Space_1 N}
    {L : ℂ → Fin (n + 1) → Space_1 N} (h : C.analytic_frame_condition T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 ≤ (N * T) ^ 2 * exists_bounded_radical_certificate (X z) := by
  have h1 := trace_denominator_estimate h hz
  have hn : 0 ≤ exists_bounded_radical_certificate (X z) := Finset.sum_nonneg fun i _ => by positivity
  have h2 : ‖X z‖ ≤ Real.sqrt (exists_bounded_radical_certificate (X z)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) hn]
    exact Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h3 : ‖X z‖ ^ 2 ≤ exists_bounded_radical_certificate (X z) := by
    calc ‖X z‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate (X z)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = exists_bounded_radical_certificate (X z) := Real.sq_sqrt hn
  calc (1 : ℝ) ≤ (N * T * ‖X z‖) ^ 2 := by nlinarith
    _ = (N * T) ^ 2 * ‖X z‖ ^ 2 := by ring
    _ ≤ (N * T) ^ 2 * exists_bounded_radical_certificate (X z) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

end w_arith.Hyperbolic_1.FiniteSetMeasure_3

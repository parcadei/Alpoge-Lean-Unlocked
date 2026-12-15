import P.TangentMinorCrossIdentity_M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialMeasures_1

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem continuous_on_meromorphic_unit (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) :
    ContinuousOn φ U.Ω := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hB⟩ := hB
    have hc : ContinuousOn (sq_le_sum_norm_pow_sq W) U.Ω :=
      continuous_complex_coordinate_function.comp_continuousOn
        (continuousOn_pi.2 fun i => (sh n X U hU).2.2.2.2.2.1 (W i) (hW i).1)
    exact (hc.log fun x hx => (hB x hx).1.ne').congr fun x hx => (hB x hx).2
  | zero => exact continuousOn_const
  | add φ ψ _ _ hφ hψ => exact hφ.add hψ
  | smul c φ _ hφ => exact hφ.const_smul c

private theorem exists_two_sided_log_bound (fl : chart_polynomial_power_bound) (hU : U.radial_contraction_condition) {B : X → ℝ} (hB : U.SeparatedBasisData B) :
    ∃ (a b : ℕ) (C : ℝ), ∀ x ∈ U.Ω, a * Real.log (tangent_minor_cross_identity U.Δ (U.p x)) ≤ C + B x ∧
      b * Real.log (tangent_minor_cross_identity U.Δ (U.p x)) + B x ≤ C := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨a, C, hC, ha⟩ := exists_power_le_mul_norm_sq fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, C', hC', hb⟩ := exists_uniform_weighted_bound hW
  refine ⟨a, b * 2, max (Real.log C) (Real.log (r * C' ^ 2)), fun x hx => ?_⟩
  have hρ : 0 < tangent_minor_cross_identity U.Δ (U.p x) := (minor_pos_iff_eval_ne_zero _ _).2 (hU.2.1 x hx)
  obtain ⟨hpos, h_loc_11024⟩ := hB x hx
  rw [h_loc_11024]
  constructor
  · have h := Real.log_le_log (pow_pos hρ a) (ha x hx)
    rw [Real.log_pow, Real.log_mul hC.ne' hpos.ne'] at h
    linarith [le_max_left (Real.log C) (Real.log (r * C' ^ 2))]
  · have h1 : tangent_minor_cross_identity U.Δ (U.p x) ^ (b * 2) * sq_le_sum_norm_pow_sq W x ≤ r * C' ^ 2 := by
      calc tangent_minor_cross_identity U.Δ (U.p x) ^ (b * 2) * sq_le_sum_norm_pow_sq W x = ∑ i, (tangent_minor_cross_identity U.Δ (U.p x) ^ b * ‖W i x‖) ^ 2 := by
            simp only [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Finset.mul_sum, mul_pow, pow_mul]
        _ ≤ ∑ _i : Fin r, C' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hb i x hx) 2
        _ = r * C' ^ 2 := by simp
    have h := Real.log_le_log (mul_pos (pow_pos hρ _) hpos) h1
    rw [Real.log_mul (pow_pos hρ _).ne' hpos.ne', Real.log_pow] at h
    exact h.trans (le_max_right _ _)

private theorem exists_absolute_log_growth_bound (fl : chart_polynomial_power_bound) (hU : U.radial_contraction_condition) {k : ℝ}
    (hk : ∀ x ∈ U.Ω, Real.log (tangent_minor_cross_identity U.Δ (U.p x)) ≤ k) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) :
    ∃ A ≥ (0 : ℝ), ∃ C : ℝ, ∀ x ∈ U.Ω, |φ x| ≤ A * (k - Real.log (tangent_minor_cross_identity U.Δ (U.p x))) + C := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨a, b, C, h⟩ := exists_two_sided_log_bound fl hU hB
    refine ⟨a + b, by positivity, C + (a + b) * |k|, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    have hl := sub_nonneg.2 (hk x hx)
    have hk' : 0 ≤ k + |k| := by linarith [neg_abs_le k]
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    have matrix_comparison_of_local_data := abs_nonneg k
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hb hl, mul_nonneg ha hk', mul_nonneg hb matrix_comparison_of_local_data]
    · nlinarith [mul_nonneg ha hl, mul_nonneg hb hk', mul_nonneg ha matrix_comparison_of_local_data]
  | zero => exact ⟨0, le_rfl, 0, fun x _ => by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    obtain ⟨A', hA', C', h'⟩ := hψ
    refine ⟨A + A', by positivity, C + C', fun x hx => ?_⟩
    have := abs_add_le (φ x) (ψ x)
    rw [Pi.add_apply]
    linarith [h x hx, h' x hx]
  | smul c φ _ hφ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    refine ⟨|c| * A, by positivity, |c| * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)

theorem exists_natural_discriminant_growth_bound (fl : chart_polynomial_power_bound) (hU : U.radial_contraction_condition) {φ : X → ℝ} (hφ : U.IsMeromorphicUnitAtCusp φ) :
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖) := by
  obtain ⟨K, -, hK⟩ := exists_uniform_normalized_eval_bound U.Δ
  have hk : ∀ x ∈ U.Ω, Real.log (tangent_minor_cross_identity U.Δ (U.p x)) ≤ Real.log K := fun x hx =>
    Real.log_le_log ((minor_pos_iff_eval_ne_zero _ _).2 (hU.2.1 x hx)) (hK _)
  obtain ⟨A, -, C, h⟩ := exists_absolute_log_growth_bound fl hU hk hφ
  refine ⟨⌈A⌉₊, ⌈A⌉₊ * Real.log K + C, fun x hx => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil A) (sub_nonneg.2 (hk x hx))
  have h2 := (le_abs_self _).trans (h x hx)
  simp only [← log_norm_cross_identity (hU.2.1 x hx)]
  linarith

end PolynomialMeasures_1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

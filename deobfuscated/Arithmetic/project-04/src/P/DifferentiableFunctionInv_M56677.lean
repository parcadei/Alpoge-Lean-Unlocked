import P.TangentMinorCrossIdentity_M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialMeasures_1

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem differentiable_function_inv (fl : chart_polynomial_power_bound) (hU : U.radial_contraction_condition) {f : X → ℂ} (hf : U.is_differentiable_function f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.is_differentiable_function f⁻¹ := by
  have hsq : ∀ x, sq_le_sum_norm_pow_sq (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  obtain ⟨a, C, hC, ha⟩ := exists_power_le_mul_norm_sq fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := exists_uniform_weighted_bound (F := fun _ : Fin 1 => f) fun _ => hf
  refine differentiable_of_weighted_bound (differentiable_germ_inv hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (shifted_ratio_nonneg U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc tangent_minor_cross_identity U.Δ (U.p x) ^ a * tangent_minor_cross_identity U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * tangent_minor_cross_identity U.Δ (U.p x) ^ b := by gcongr
    _ = C * (tangent_minor_cross_identity U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem separated_basis_zero : U.SeparatedBasisData 0 :=
  ⟨1, fun _ _ => 1, fun _ => boundary_condition_const 1, fun x _ => by simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]⟩

theorem separated_basis_alpha : U.SeparatedBasisData U.α := by
  have hsq : ∀ x, sq_le_sum_norm_pow_sq (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + exists_bounded_radical_certificate (U.p x) :=
    fun x => by simp [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (boundary_condition_const 1) (fun j => ?_) i
    simpa using differentiable_polynomial_eval_2 (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨one_add_radical_bound_pos _, rfl⟩

theorem separated_basis_add {B B' : X → ℝ} (hB : U.SeparatedBasisData B) (hB' : U.SeparatedBasisData B') : U.SeparatedBasisData (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => admissible_mul_discriminant (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : sq_le_sum_norm_pow_sq (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      sq_le_sum_norm_pow_sq W x * sq_le_sum_norm_pow_sq W' x := by
    simp only [sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end PolynomialMeasures_1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

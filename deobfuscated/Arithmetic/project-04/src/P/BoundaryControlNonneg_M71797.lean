import P.FinsumConstOfFinite_M38905
import P.LogNormSqMul_M31262

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.PolynomialMeasure_8
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1}

omit [TopologicalSpace X] in
theorem exists_nonvanishing_linear_combination_1 {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < sq_le_sum_norm_pow_sq W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((radical_bound_eq_zero_iff _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem norm_sum_mul_sq_le {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ exists_bounded_radical_certificate c * exists_bounded_radical_certificate v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem boundary_control_nonneg (sh : extend_family_off_zero_locus) (local_congruence_of_intertwining : meromorphic_differential_condition) (hC : C.radial_contraction_condition) {B : X → ℝ} (hB : C.SeparatedBasisData B)
    {δ : ℝ} (h : C.boundary_control B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval hC.1
  rw [← directional_order_condition.constant_fin_one_eq_self ξ] at hξ
  obtain ⟨c, hc⟩ := exists_nonvanishing_linear_combination_1 W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.is_differentiable_function fun x => ∑ j, c j * W j x :=
    differentiable_function_sum fun j _ => admissible_mul_discriminant (boundary_condition_const _) (hW j)
  obtain ⟨exists_weighted_homogeneous_monic_relation, hT⟩ := boundary_control_log_norm sh local_congruence_of_intertwining hC hw hξ hc
  refine boundary_control_mono sh hC exists_weighted_homogeneous_monic_relation h hT (c := Real.log (1 + exists_bounded_radical_certificate c)) fun z hz x hx => ?_
  have eva_108 : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, h_loc_11024⟩ := hB x hx.1
  rw [h_loc_11024, ← Real.log_mul hpos.ne' (one_add_radical_bound_pos c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 eva_108) 2) ((norm_sum_mul_sq_le c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.PolynomialMeasure_8

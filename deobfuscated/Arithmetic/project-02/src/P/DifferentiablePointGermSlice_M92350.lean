import P.RadialContractionSlice_M86023

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace ContinuousAnalysis

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X (n + 1)} {a : Space_1 (n + 1)}

theorem differentiable_point_germ_slice (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) :
    (U.slice a).DifferentiablePointGerm f := by
  refine ((sh n X _ (radial_contraction_slice sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (mem_slice_iff U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := exists_local_evaluation_chart sh hU hxU
  refine ⟨_, _, chart_condition_precomp_embedding U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (differentiable_lattice_product a).differentiableOn fun _ hz => hz

theorem differentiable_function_slice (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.is_differentiable_function f) :
    (U.slice a).is_differentiable_function f := by
  obtain ⟨b, C, hC, h⟩ := (radical_growth_bound hf).exists
  obtain ⟨K, hK, hle⟩ := affine_embedding_growth_bound a
  refine differentiable_of_polynomial_growth (differentiable_point_germ_slice sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (mem_slice_iff U a x).1 hx
  rw [eval_slice_discriminant, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (one_add_radical_bound_pos _).le

theorem separated_basis_slice (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.SeparatedBasisData B) :
    (U.slice a).SeparatedBasisData B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => differentiable_function_slice sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem le_slice_density : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := affine_embedding_growth_bound a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((mem_slice_iff U a x).1 hx).2] at this
  rw [BoundaryClosedFlags.α, BoundaryClosedFlags.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (one_add_radical_bound_pos _).ne']
  exact Real.log_le_log (one_add_radical_bound_pos _) this

omit [TopologicalSpace X] in
theorem slice_density_le : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := norm_sq_le_lattice_transform a ((U.slice a).p x)
  rw [((mem_slice_iff U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (one_add_radical_bound_pos _) (by linarith)

end ContinuousAnalysis

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

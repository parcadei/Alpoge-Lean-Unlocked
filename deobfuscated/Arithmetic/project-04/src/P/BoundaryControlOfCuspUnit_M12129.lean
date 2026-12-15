import P.BoundaryControlNonneg_M71797

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace PolynomialMeasure_8

theorem boundary_control_of_cusp_unit (local_congruence_of_intertwining : meromorphic_differential_condition) (en : meromorphic_extension_condition_8) (el : meromorphic_derivative_condition_1) {X : Type} [TopologicalSpace X]
    {C : BoundaryClosedFlags X 1} (hC : C.radial_contraction_condition) {φ : X → ℝ} (hφ : C.IsMeromorphicUnitAtCusp φ) : C.boundary_control φ (C.residue_degree_eq_finrank_of_surjective φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, exists_weighted_homogeneous_monic_relation, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := exists_weighted_homogeneous_monic_relation φ a ((local_congruence_of_intertwining 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [curve_cover_derivation_estimate hC.1 h]

end PolynomialMeasure_8

open PolynomialMeasure_8 in
theorem analytic_differential_estimate_1 : analytic_derivative_condition_105 := by
  intro sh _ local_congruence_of_intertwining en el X _ C hC
  refine ⟨fun _ _ => curve_cover_derivation_estimate hC.1, curve_cover_derivation_estimate hC.1 (boundary_control_of_contraction sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval hC.1
    have h_loc_11991 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact curve_cover_derivation_estimate hC.1 (boundary_control_log_norm sh local_congruence_of_intertwining hC hf h_loc_11991 fun x hx => h₀ x hx.1).1
  · exact boundary_control_nonneg sh local_congruence_of_intertwining hC hB (boundary_control_of_cusp_unit local_congruence_of_intertwining en el hC (Submodule.subset_span hB))
  · have h := boundary_control_of_cusp_unit local_congruence_of_intertwining en el hC hφ
    refine ⟨h, fun c => curve_cover_derivation_estimate hC.1 (boundary_control_smul hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      curve_cover_derivation_estimate (C := C.pull π) hC.1 (boundary_control_pullback hC h hπ)⟩
    have h' := boundary_control_of_cusp_unit local_congruence_of_intertwining en el hC hψ
    exact ⟨curve_cover_derivation_estimate hC.1 (boundary_control_add hC h h'), fun ⟨_, hc⟩ =>
      boundary_control_mono sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace

import Mathlib
import P.AdjointGeneratingTriple_M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma analytic_paired_matrix_lift {g : ℕ} (blo_104 : matrix_analytic_on ℝ (lift_paired_indices (g := g)) (weight_submonoid g)) (α : ℂ → invariant_forms_submodule g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ weight_submonoid g) (φ : upper_half_plane_relation g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (lift_paired_indices (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have h_loc_576 : ∀ i j, AnalyticAt ℝ (fun z => lift_paired_indices (α z) i j) u := fun i j =>
    (blo_104 i j (α u) hu).comp hα'
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (fun z => φ (lift_paired_indices (α z))) =
      fun z => ∑ i, ∑ j, lift_paired_indices (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (lift_paired_indices (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (h_loc_576 i j).mul analyticAt_const

theorem integral_matrix_condition_holds_2 : adjoint_generators_of_polynomial_atlas := by
  intro derivation_coordinate_eq_sum tensor_valuation_bound submodule_continuity g α Δ L hΔ hα hmaps mem_subfield_of_algebraic_sequence hu2 hN hL exi_115
  have blo_104 : matrix_analytic_on ℝ (lift_paired_indices (g := g)) (weight_submonoid g) := (tensor_valuation_bound g).2.1
  have hdiff : ∀ u ∈ Δ, lift_paired_indices (α u) - lift_paired_indices (α mem_subfield_of_algebraic_sequence) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have h_loc_8339 : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (lift_paired_indices (α z)) - φ (lift_paired_indices (α mem_subfield_of_algebraic_sequence))) Δ := fun z hz =>
      (analytic_paired_matrix_lift blo_104 α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have house_zero_2 : (fun z => φ (lift_paired_indices (α z)) - φ (lift_paired_indices (α mem_subfield_of_algebraic_sequence))) =ᶠ[𝓝 mem_subfield_of_algebraic_sequence] 0 := by
      filter_upwards [exi_115] with z hz
      simp [← map_sub, h_loc_8339 _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 house_zero_2 hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, RelatedMatrixImages (lift_paired_indices (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : lift_paired_indices (α u) * a - a * lift_paired_indices (α u) =
        (lift_paired_indices (α mem_subfield_of_algebraic_sequence) * a - a * lift_paired_indices (α mem_subfield_of_algebraic_sequence)) +
          ((lift_paired_indices (α u) - lift_paired_indices (α mem_subfield_of_algebraic_sequence)) * a - a * (lift_paired_indices (α u) - lift_paired_indices (α mem_subfield_of_algebraic_sequence))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, lift_paired_indices (α u) * lift_paired_indices (α u) = -1 := fun u hu =>
    ((derivation_coordinate_eq_sum g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => lift_paired_indices (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (blo_104 i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    submodule_continuity g ℂ Δ (fun u => lift_paired_indices (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu mem_subfield_of_algebraic_sequence hu2⟩

end SiegelGeometry.holds_for_admissible_forms

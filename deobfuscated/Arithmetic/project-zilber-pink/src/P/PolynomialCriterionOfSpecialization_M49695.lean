import P.ProjectiveGeneratorsTrdegBound_M32688
import P.AuxiliaryPolynomialBounds_M96979
import P.AevalPderivPolynomialAeval_M59550

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.polynomial_ideal_degree_condition
open Matrix finite_scale_index.holds_after_finite_extension finite_scale_index.L

theorem polynomial_criterion_of_specialization (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (analytic_condition_of_graded_generators : differential_continuity_condition_36) (comp_add_vector : commutator_in_span_conjugate_differences) (finite_criterion_of_specialization : adjoint_span_continuity_condition) : auxiliary_polynomial_valuation_comparison := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := finite_scale_index.lie_matrix_subgroup.AnalyticMatrixPullback.exists_matrix_action analytic_condition_of_graded_generators finite_criterion_of_specialization P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine rational_subspace_weight_condition.bounded_orbit_reduction lie_normalizer_reduction_1 D (fun γ : GermExpressionBound g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.der_100 γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, evr_100, blm_100⟩ := comp_add_vector _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, evr_100 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (blm_100 b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← ad_sub_1, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end finite_scale_index.H.polynomial_ideal_degree_condition

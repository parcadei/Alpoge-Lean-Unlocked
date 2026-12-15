import P.ExistsBoundedReductionOfLocalBounds_M42699
set_option autoImplicit false

namespace SmoothHypersurfaces_1.centralizes_rational_vector
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem finite_matrix_bound_of_independence : bounded_reduction_derivative_condition → SearchEncodingBounds → exists_spanning_family_with_det_norm_sq → scaled_nilpotent_norm_sq_le_commutator_sum → vector_family_growth_condition → derivative_bound_condition → analytic_derivative_condition_61 := by
  intro eigenvalue_valuation_eq_of_integral_left_mul _ gp not_countable_image_ball hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := not_countable_image_ball r
  have inj := (eigenvalue_valuation_eq_of_integral_left_mul r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff exi_110 inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ h_loc_15490 cont_diff_at_smul_fderiv_apply h_arg_8506 has_deriv_at_matrix_subst pos
  have pos' : 0 < vector_family_size fun a => exi_110 (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => exi_110 (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => exi_110 (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (exi_110 ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (h_arg_8506 a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, exi_110 (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => exi_110 (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ h_loc_15490 cont_diff_at_smul_fderiv_apply h_arg_8506 has_deriv_at_matrix_subst pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨h_loc_15490.2.self_of_nhds, cont_diff_at_smul_fderiv_apply⟩ hω

end SmoothHypersurfaces_1.centralizes_rational_vector

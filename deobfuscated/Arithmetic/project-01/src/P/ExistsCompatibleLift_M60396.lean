import P.DifferentialWeierstrassCoordinates_M32608
import P.AlgebraicIndependentOfAdjoinEqTop_M52166

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationSubfield
open IntermediateField GT ValuedFieldExtensions_6 Submodule Set
open DynamicalSetting_1 (base_field)

theorem mem_place_image_iff {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ res_100 φ G ↔ ∃ g ∈ G, (g, b) ∈ transfer_invariant_valuation_predicate φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, projection_mem_transfer.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (projection_mem_transfer.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem exists_compatible_lift : UniformBounds_1.number_field_valuation_of_dehomogenization := by
  intro exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd _ norm_kronecker_eq_mul exi_138 pair_property_of_singleton model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb exists_monic_division_degree_bound exists_injective_matrix_extension lo hc hs gt
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field (adjoin base_field (range s))
  have hc' := fun c => projection_mem_transfer.2 (hc c)
  have hs' := fun j => projection_mem_transfer.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames dvd_of_frequently_pow_dvd fg tb exists_monic_division_degree_bound exists_injective_matrix_extension hc' hs'
  obtain ⟨D, f, -⟩ := (exists_homogeneous_of_bounded_polynomial Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (exists_homogeneous_of_bounded_polynomial _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, dyadic_quadratic_valuation_bound⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => exists_injective_matrix_extension (x' m)
  refine valuation_specialization norm_kronecker_eq_mul exi_138 pair_property_of_singleton fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) dyadic_quadratic_valuation_bound.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := homogeneous_mem_span_of_degree_gt (k := base_field) (F := fun w => valuation_bounded_submodule D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (exists_bounded_conjugate_fields hc' hs')
    (fun _ _ h => hypersurface_bound_of_jacobian hc' tb exists_monic_division_degree_bound.2.1 hs' a h) b'.1 dyadic_quadratic_valuation_bound
    (fun c p => (exists_valuation_adapted_coordinates (fun m => projection_mem_transfer.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨mem_valuation_submodule_iff.2 fun O _ => vanishing_of_opposite_linear_forms.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (mem_place_image_iff.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb exists_monic_division_degree_bound exists_injective_matrix_extension lo hc hs (fun j => projection_mem_transfer.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => mem_place_image_iff.2 ((h r p).imp fun _ q => ⟨mem_valuation_submodule_iff.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨mem_valuation_submodule_iff.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => mem_valuation_submodule_iff.1 (m α)⟩
end UniformBounds_1.ValuationSubfield

import P.SquareCornerBounds_M00159
import P.ExistsMapOfProjectiveRelations_M75138

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.ValuedSubfields_1
open finite_scale_index finite_scale_index.RationalBoxApproximation

theorem exists_bezout_on_zero_locus (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : SiegelGeometry.F.complex_binary_matrix) (le_pow_of_exponent_le : SiegelGeometry.F.zilber_pink_height_bound_8) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36)
    (al : finite_scale_index.alg_of_size_of_invariant_siegel_quot) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (exists_valuation_comparison_family : dehomogenization_coeff_spec_1) (sp : valuative_field_condition_2) (bounded_aeval_int : finite_scale_index.absolute_value_hypothesis) : finite_encoding_bound := fun D Γ ar => by
  have s := (optional_place_transition n1 power_growth_estimate_of_le_pow le_pow_of_exponent_le exists_bounded_integer_kernel_generators p2 lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action al symplectic_comparison_of_auxiliary_bounds reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family sp).1 bounded_aeval_int D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := bounded_aeval_int D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := exists_map_of_projective_relations n1 exists_bounded_integer_kernel_generators p2 lv symplectic_comparison_of_auxiliary_bounds reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family sp B ar
  have c : ∀ W, SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ) W ↔ SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, arithmeticAction_1 γ x ∈ W := fun W => by
    rw [k.c'.cl, subgroup_image_eq_orbit, saturation_eq_self_iff]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold finite_scale_index.exists_convex_interpolation_data finite_scale_index.matrix_domain_condition at b
  rw [k.e] at b
  exact b

end PolynomialMethods.B.ValuedSubfields_1

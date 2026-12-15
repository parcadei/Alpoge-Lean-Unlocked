import P.SquareCornerBounds_M00159
import P.BlockMemLieAlgebraIff_M81612
import P.ExistsMapOfProjectiveRelations_M75138
import P.ExistsRingMapsWithNilpotentImages_M58304
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.FiniteRelationWitnesses
open finite_scale_index Set PolynomialMatrix_4

@[reducible] def map_tensor_action_1 (n : ℕ) : MulAction (matrix_transformation_group n) (complex_coordinate_condition n ℝ) where
  smul := arithmeticAction_1
  one_smul := RationalBoxApproximation.one_matrix_action
  mul_smul := RationalBoxApproximation.matrix_mul_action_eq_comp_apply
attribute [local instance] map_tensor_action_1
variable {D : IsHypersurfacePresentation} {Γ N : Subgroup (matrix_transformation_group D.n)} {i R : ℕ}
theorem exists_uniform_integral_span_bound (h : sta_100 D.L D.y₀ Γ i) : is_arithmetic_subgroup D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.CanonicalHeights_1) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : finite_encoding_bound)
include lv exists_valuation_comparison_family
theorem is_algebraic_of_mem_adjoin_1 (h : sta_100 D.L D.y₀ Γ i) : Closed_1 D.L D.y₀ Γ = SiegelGeometry.F.Closed_1 D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) :=
  funext fun W => propext (exists_valuation_comparison_family D Γ (fun γ g => RationalBoxApproximation.mem_unit_bound_of_transformation lv (h.1 γ g)) W)
theorem exi_104 (h : sta_100 D.L D.y₀ Γ i) {V} (c : Closed_1 D.L D.y₀ Γ V) : mem_of_iterate_smul_relation Γ V ⊆ V := by
  rw [is_algebraic_of_mem_adjoin_1 lv exists_valuation_comparison_family h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include exists_bezout_on_zero_locus
theorem matrix_reduction_of_auxiliary_bounds (h : sta_100 D.L D.y₀ Γ i) : OrthogonalParitySystem (Closed_1 D.L D.y₀ Γ) (CutOutInWeight_1 D.L D.y₀ Γ) := by
  have dot_product_ad_eq : ∀ {δ V}, CutOutInWeight_1 D.L D.y₀ Γ δ V → Closed_1 D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨dot_product_ad_eq, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (exists_bezout_on_zero_locus D Γ (exists_uniform_integral_span_bound h)).1.wf (range fun δ : ℕ => {J ∈ prime_quotient_substitution_relations D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm_1 D.L D.y₀ Γ k f},
    ∀ B, IntegralDifferentialBasis D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← is_algebraic_of_mem_adjoin_1 lv exists_valuation_comparison_family h]
      exact dot_product_ad_eq (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem definable_chart_fiber_condition (galois_valuation_estimate : cut_out_in_weight_translate_and_iterate) (h : sta_100 D.L D.y₀ N i) (h' : sta_100 D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (matrix_transformation_group D.n), T.card ≤ i ∧ NoetherianSetSystem Γ T (i ^ 2) (Closed_1 D.L D.y₀ N) (Closed_1 D.L D.y₀ Γ) (dyadic_derivation_condition D.L D.y₀ N) (dyadic_derivation_condition D.L D.y₀ Γ)
      (CutOutInWeight_1 D.L D.y₀ N) (CutOutInWeight_1 D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.norm_kronecker_eq_mul 1 := fun γ g => RationalBoxApproximation.mem_unit_bound_of_transformation lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := exists_bezout_on_zero_locus D N (exists_uniform_integral_span_bound h)
  rw [← is_algebraic_of_mem_adjoin_1 lv exists_valuation_comparison_family h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, matrix_reduction_of_auxiliary_bounds lv exists_valuation_comparison_family exists_bezout_on_zero_locus h, matrix_reduction_of_auxiliary_bounds lv exists_valuation_comparison_family exists_bezout_on_zero_locus h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => galois_valuation_estimate D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, exi_104 lv exists_valuation_comparison_family h', RationalBoxApproximation.orbit_image_of_sequence_subset l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => smul_eq_cast_mul_vec (exi_104 lv exists_valuation_comparison_family h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := RationalBoxApproximation.specialization_bounds_eq lv (le g) u1
    exact ⟨U', v1, v2 ▸ mem_subfield_of_algebraic_sequence.image _, (RationalBoxApproximation.closure_arithmetic_image n (le g) _).trans (congrArg _ v2)⟩
end PolynomialMethods.B.FiniteRelationWitnesses
namespace PolynomialMethods.B
open finite_scale_index PolynomialMatrix_4 FiniteRelationWitnesses

theorem modular_matrix_of_polynomial_projection (lv : F.CanonicalHeights_1) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) : analytic_regularity_condition_10 := fun exists_bezout_on_zero_locus galois_valuation_estimate D Λ Γ R C exi_138 a b local_congruence_of_intertwining h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', h_loc_9356, h_loc_18714⟩ := a.2
  obtain ⟨N, U, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := exists_quartic_duplication_matrix (H := D.norm_kronecker_eq_mul 1) (fun γ g => t2 γ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g)) fun γ g => h_loc_18714 γ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g)
  have i : sta_100 D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, eight_mul_sq_le_add_three_cube.trans (Nat.factorial_le (Nat.mul_le_mul t1 h_loc_9356)), fun γ g => mixed_sum_le_cube γ (RationalBoxApproximation.mem_unit_bound_of_transformation lv g)⟩
  obtain ⟨P, -, p⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate i b n1 polynomial_bound_by_sixth_power
  obtain ⟨Q, bracket_quadratic_form_le, q⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate i a power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  let := map_tensor_action_1 D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.exists_prime_le_of_derivative_det_not_mem h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.measure_singleton_eq_zero (Nat.le_add_left _ _)).mul (Le.measure_singleton_eq_zero (Nat.le_add_left _ _))).norm_group_error_le
  exact valuation_comparison_of_relations (exi_138.mono (Nat.le_add_left _ _)) ((f.pow Le.exists_exponential_counting_parameters).mul ((Le.pow Le.exists_exponential_counting_parameters (Le.hei_100 bracket_quadratic_form_le f)).mul ((Le.hei_100 bracket_quadratic_form_le f).mul (Le.measure_singleton_eq_zero ((local_congruence_of_intertwining
    (valuation_comparison_of_relations (exi_138.mono (Nat.le_add_left _ _)) ((f.pow Le.exists_exponential_counting_parameters).mul (Le.measure_singleton_eq_zero (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end PolynomialMethods.B

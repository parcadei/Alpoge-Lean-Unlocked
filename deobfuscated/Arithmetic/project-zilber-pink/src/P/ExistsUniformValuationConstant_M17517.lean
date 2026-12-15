import P.ExistsMultipleOfEigenvalueMem_M60058
import P.ExistsFiniteFiberOffExceptionalSet_M86209

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Closed_1 exists_valuation_comparison_family)
open is_admissible_matrix (polynomial_sum_bound co bounded_doubled_coordinates)

theorem homogeneous_elimination_refl_1 {κ : Type} (v : κ → ℂ) : HomogeneousEliminationData v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem exists_uniform_valuation_constant_1 (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) {g r M : ℕ} {𝔲 : is_admissible_matrix.Sub r} {B : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (valuation_bound_polynomial_eval : analytic_polynomial_principle e) (ad_cube_apply_eq_ad_apply : 3 ∣ M) {𝒮 h_arg_878} (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒮) (h_loc_9047 : is_admissible_matrix.ThetaMonodromyCriterion (g + g) (r + r) M h_arg_878) (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲)
    (h_arg_43 : is_admissible_matrix.dist_le_of_observable_family_close (g + g) (r + r) M (mem_subfield_of_algebraic_sequence 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {Θ : complex_coordinate_condition B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 h_arg_1630} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ h_arg_1630) (W) :
    Closed_1 (B.X r ×ˢ B.X r) (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ p.1) (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ p.2)) W ↔
      Closed_1 (B.X r ×ˢ B.X r) (exists_valuation_comparison_family fun p => PeriodDomainRepresentation.exists_generators_with_coordinate_ratios h_arg_43.θ Θ (sec_103 e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, exists_injective_matrix_extension⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T, HomogeneousEliminationData (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ u)
  have h_mem_2281 : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform _ _, ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲)) T, HomogeneousEliminationData (h_arg_43.θ T) (h_arg_43.θ Z) := fun T t Z u =>
    (h_arg_43.sep T t Z u.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks h.1.1
  have power_growth_estimate_of_le_pow := fun p (h : p ∈ B.X r ×ˢ B.X r) => is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks h.2.1
  have polynomial_bound_by_sixth_power := fun p (h : p ∈ B.X r ×ˢ B.X r) => coordinate_product_ne_zero (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have wei_130 := fun p (h : p ∈ B.X r ×ˢ B.X r) => (automorphy_factor_mem_1 valuation_bound_polynomial_eval).2 h
  have eight_mul_sq_le_add_three_cube : ∀ p ∈ B.X r ×ˢ B.X r, co M (polynomial_sum_bound p.1.1 p.2.1) ≠ 0 := fun p h => is_admissible_matrix.C.coeff_ne_zero_of_det_transform (T := polynomial_sum_bound p.1.1 p.2.1) h_loc_9047 (wei_130 p h).1
  have mixed_sum_le_cube : ∀ p ∈ B.X r ×ˢ B.X r, Θ (bound_succ_of_transfer e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (wei_130 p h).2
  have shifted_commutator_sandwich_eq_zero := fun p h => And.intro (n1 p h) (coordinate_product_ne_zero (n0 _ h.2.1) (polynomial_bound_by_sixth_power p h))
  have mul_106 := fun p h => And.intro (power_growth_estimate_of_le_pow p h) (coordinate_product_ne_zero (n1 p h) (polynomial_bound_by_sixth_power p h))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (coordinate_product_ne_zero (n1 p h) (power_growth_estimate_of_le_pow p h)))
  have scaled_product_le_scaled_sq := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (coordinate_product_ne_zero (power_growth_estimate_of_le_pow p h) (polynomial_bound_by_sixth_power p h))
  have connected_invariant_open_comparison := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (coordinate_product_ne_zero (n0 _ h.1.1) (polynomial_bound_by_sixth_power p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := associated_of_dvd_of_support_subset 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (𝒟.θ p.2.1) (sum_vanishes_iff_on_uniqueness_sets (θ p.1.2) (θ p.2.2))) shifted_commutator_sandwich_eq_zero
      (closed_of_reindex c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets, PeriodDomainRepresentation.exists_generators_with_coordinate_ratios]; ring)
    have c2 := associated_of_dvd_of_support_subset 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (co M p.1.1) (sum_vanishes_iff_on_uniqueness_sets (θ p.1.2) (θ p.2.2))) mul_106
      (closed_of_reindex c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets]; ring)
    have curve_point_vanishing_of_fiber_hypotheses := closed_coordinate_relation x valuation_bound_polynomial_eval ad_cube_apply_eq_ad_apply b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (co M p.1.1) (co M p.2.1)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      (closed_of_reindex c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets]; ring)
    refine bounded_generated_family_transfer a.l a.b.hB1 h_arg_43 (fun p : B.P r × B.P r => polynomial_sum_bound p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (bound_succ_of_transfer e p.1.2 p.2.2)) (fun p h => ⟨(wei_130 p h).1, mixed_sum_le_cube p h⟩)
      (fun p h T t => ?_) (closed_of_homogeneous_reparametrization (φ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (co M p.1.1) (co M p.2.1))
        (closed_of_reindex curve_point_vanishing_of_fiber_hypotheses Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨eight_mul_sq_le_add_three_cube p h, mixed_sum_le_cube p h, ?_⟩)
    · have m := (saturation_of_divisor_data.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (mem_auxiliary_iff_exists_sum a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := homogeneous_elimination_sum (homogeneous_elimination_sum (sp _ m.1.1 _ u) (homogeneous_elimination_refl_1 (θ p.1.2))) (homogeneous_elimination_sum (sp _ m.2.1 _ u') (homogeneous_elimination_refl_1 (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), mem_closed_of_equivalent c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (combine_algebra_blocks.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (combine_algebra_blocks.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, ist_101, ite_101⟩ := exists_injective_matrix_extension k.1 (none, u') (.inr rfl)
      obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_injective_matrix_extension (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, ist_101, ite_101, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, sum_vanishes_iff_on_uniqueness_sets]; ring⟩
  · have s := (saturation_of_divisor_data.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p.1.1, ∀ Z' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (mem_auxiliary_iff_exists_sum a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := homogeneous_elimination_sum (h_mem_2281 (polynomial_sum_bound p.1.1 p.2.1) (wei_130 p (s h)).1 _ t) (homogeneous_elimination_refl_1 (Θ (thi_100 e p.1.2 p.2.2)))
      mem_closed_of_equivalent c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := associated_of_dvd_of_support_subset h_arg_43 (fun p : B.P r × B.P r => polynomial_sum_bound p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (bound_succ_of_transfer e p.1.2 p.2.2)) (fun p h => ⟨eight_mul_sq_le_add_three_cube p h, mixed_sum_le_cube p h⟩) c
    have c2 := product_theta_of_lie_height x valuation_bound_polynomial_eval ad_cube_apply_eq_ad_apply b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (co M p.1.1) (co M p.2.1)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      (exists_polynomial_lift_with_support c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [sum_vanishes_iff_on_uniqueness_sets, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have curve_point_vanishing_of_fiber_hypotheses := bounded_generated_family_transfer a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (co M p.2.1) (sum_vanishes_iff_on_uniqueness_sets (θ p.1.2) (θ p.2.2))) scaled_product_le_scaled_sq
      (fun p h T t => ⟨_, st p h T t _ (is_admissible_matrix.mem_analytic_sequence_of_transform _ (s h).2.1), rfl, rfl⟩)
      (closed_of_reindex c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets]; ring)
    have integer_ring_criterion_of_saturation := bounded_generated_family_transfer a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => sum_vanishes_iff_on_uniqueness_sets (𝒟.θ p.1.1) (sum_vanishes_iff_on_uniqueness_sets (θ p.1.2) (θ p.2.2))) connected_invariant_open_comparison
      (fun p h T t => ⟨_, st p h _ (is_admissible_matrix.mem_analytic_sequence_of_transform _ (s h).1.1) T t, rfl, rfl⟩)
      (closed_of_reindex curve_point_vanishing_of_fiber_hypotheses (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets]; ring)
    exact closed_of_reindex integer_ring_criterion_of_saturation (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets, PeriodDomainRepresentation.exists_generators_with_coordinate_ratios]; ring
end ArithmeticMatrix.T

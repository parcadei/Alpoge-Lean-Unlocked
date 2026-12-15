import P.GeneratedLeOfSubset_M15673

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index PeriodDomainRepresentation SiegelGeometry.F IndexedLocus
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (SiegelGeometry.GermExpressionBound G) := have : Countable (SiegelGeometry.upper_half_plane_relation G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (matrix_transformation_group n) := have : Countable (transform_compatible n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem conjugate_projector_intertwining (a₀ : EmbeddingWeightHypotheses) (lv : F.CanonicalHeights_1) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, lie_subspace_compatible l x → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 → Closed_1 (B.X r) 𝓕 (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x))) (em : Closed_1 (B.X r) 𝓕 ∅)
    (local_orbit_comparison : ∀ W (𝒞 : Set (Set (B.P r))), matrix_domain_condition (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, Closed_1 (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : lie_subspace_compatible l x) (power_growth_estimate_of_le_pow : is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : matrix_domain_condition (B.X r) 𝓕 W)
    (ad_mul_vec_decomposition : p ∈ W) (tez_100 : W ⊆ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) (twm_100 : W ⊆ map_aeval_eq_zero_of_ker_le M 𝔲 p) : ∃ b ∈ analytic_sequence_of_auxiliary_hypotheses l x, b ∈ mem_of_iterate_smul_relation M {p} ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 b) b = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p ∧
      lie_subspace_compatible (l ⊓ witt_lie_lift 𝔲 b) b ∧ W ⊆ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (l ⊓ witt_lie_lift 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => congruence_preserves_membership (γ := γ) (δ := δ) height_bound_of_valuation_bounds l1 auxiliary_polynomial_substitution_1 (is_admissible_matrix.germ_computable_of_mem (M := M) a₀.l u) (generated_le_of_subset lv _ h3 v) hp
  have local_sq_error_cutoff_estimate : ∀ γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ δ ∈ B.D.norm_kronecker_eq_mul M, ∀ b ∈ analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p,
      lie_subspace_compatible l b ∧ SmallRangeSequence (witt_lie_lift 𝔲 (aeval_preserves_congruence γ δ p)) b ∧ analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p = analytic_sequence_of_auxiliary_hypotheses l b ∩ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 (aeval_preserves_congruence γ δ p)) b ∧
        dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 (aeval_preserves_congruence γ δ p)) b = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨evr_100, blm_100, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := ((L _ _).2 shifted_commutator_sandwich_eq_zero).2.2.1 b hb.2
    exact ⟨evr_100, (mul_106 b).1 hb.2, by rw [blm_100, c2], curve_point_vanishing_of_fiber_hypotheses.trans matrix_submodule_bound_combined⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, int_109⟩ := local_orbit_comparison _
    ((fun q : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n => mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence q.1 q.2 '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p)) ''
      {q | q.1 ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M ∧ q.2 ∈ B.D.norm_kronecker_eq_mul M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show Closed_1 _ _ (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨evr_100, blm_100, def_100, -⟩ := local_sq_error_cutoff_estimate γ u δ v b hb
        obtain ⟨par_102, auxiliary_height_bound, -⟩ := ((L l b).2 evr_100).2.2.2 _ ((L _ b).1 blm_100).1
        have := al _ b par_102 (le_inf power_growth_estimate_of_le_pow le_sup_right)
        rwa [auxiliary_height_bound, ← def_100] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := tez_100 hw
      obtain ⟨γ₂, le_one_sub_inv_mul, δ₂, iterate_two_pow_le_ack, b₂, iterate_ack_le_higher_ack, e2⟩ := twm_100 hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) le_one_sub_inv_mul, mul_mem (inv_mem a2) iterate_two_pow_le_ack⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, iterate_ack_le_higher_ack, ?_⟩, e1⟩
      have ist_101 := is_admissible_matrix.germ_computable_of_mem a₀.l a1
      rw [paired_matrix_action_mul a₀ (is_admissible_matrix.germ_computable_of_mem a₀.l le_one_sub_inv_mul) (is_admissible_matrix.admissible_inv a₀.l ist_101) _ _ (((L _ p).2 (nm p hp)).2.1 iterate_ack_le_higher_ack),
        show aeval_preserves_congruence γ₂ δ₂ b₂ = aeval_preserves_congruence γ₁ δ₁ b₁ from e2.symm.trans e1, exists_monomial_phase_transform a₀ ist_101 _ (lx.2.1 a3)])
  obtain ⟨b, hb, permuted_coordinate_valuation_gap, -⟩ := exists_mutual_orbit_representative a₀ (fun _ z => lx.2.1 z.1) (int_109 ad_mul_vec_decomposition)
  obtain ⟨γ', u', δ', v', p₀, f670928, antilinear_part_eq⟩ := id permuted_coordinate_valuation_gap
  rw [show p₀ = p from f670928] at antilinear_part_eq
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := local_sq_error_cutoff_estimate γ u δ v b hb
  have variable_degree_and_coeff_sum_le := lx.2.1 hb.1
  have auxiliary_height_bound : dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 b) b = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p := by rw [antilinear_part_eq]; exact (mm γ' u' δ' v').2.2
  have polynomial_matrix_data_1 := (((L _ b).2 ((L _ b).1 blm_100).1).2.2.2 _ (nm b variable_degree_and_coeff_sum_le)).2.2.2.2 (by rw [inf_eq_right.2 (witt_splitting_of_transform a₀ blm_100 le_sup_right)]; omega)
  obtain ⟨ideal_polynomial_data, hlo_149, -⟩ := ((L l b).2 evr_100).2.2.2 _ (nm b variable_degree_and_coeff_sum_le)
  exact ⟨b, hb.1, permuted_coordinate_valuation_gap, auxiliary_height_bound, ideal_polynomial_data, int_109.trans (orbit_locus_mono (by rw [hlo_149]; exact def_100.le.trans (Set.inter_subset_inter_right _ polynomial_matrix_data_1)))⟩

theorem analytic_subfield_of_small_coordinates (a₀ : EmbeddingWeightHypotheses) (lv : F.CanonicalHeights_1) : analytic_substitution_condition_1 := by
  intro height_bound_of_valuation_bounds l1 exi_136 al wei_121 ge sl S g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (al g) (wei_121 g)) (ThresholdIndexedPath.eve_100 (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, wei_121⟩, ge, sl⟩ h3 f a V is_adic_complete_span_singleton sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : FiniteRelationWitnesses g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : FiniteRelationWitnesses g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_loc_16484 : ∀ (b : FiniteRelationWitnesses g M), ∀ x ∈ b.B.X b.r, (f b).map_aeval_eq_zero_of_ker_le.sd x + Module.finrank ℚ b.𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, mem_subfield_of_algebraic_sequence⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, lie_subspace_compatible l x ∧ is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, lie_subspace_compatible l x ∧ is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 h_arg_4013 admissible_subobject analytic_matrix_bounds t E' e' h s1 s2 R mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p coordinate_condition_comp z0 => ?_⟩
  have no := algebra_tower_comparison a₀.G (f a).map_aeval_eq_zero_of_ker_le
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := is_adic_complete_span_singleton; exact fun _ h => h.1
  have hp := VX coordinate_condition_comp
  have s0 := matrix_domain_of_algebraically_closed (S := (f a).map_aeval_eq_zero_of_ker_le) (K := Alg_100) a₀.G hp
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := exists_orbit_with_local_defect a₀.G.f.symplectic_shift no (period_function_space_2 M a.𝔲) s0 (is_admissible_matrix.point_closure_subset_closed is_adic_complete_span_singleton coordinate_condition_comp)
  obtain ⟨l, m1, x, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := mem_subfield_of_algebraic_sequence W twm_100
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, power_growth_estimate_of_le_pow⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have mul_vec_eq_zero_of_det_ne_zero := mul_vec_eq_zero_of_det_ne_zero i; have determinant_product_equations_of_pos := determinant_product_equations_of_pos i
  rw [hl] at s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, auxiliary_height_bound, ideal_polynomial_data, hlo_149⟩ := conjugate_projector_intertwining a₀ lv height_bound_of_valuation_bounds l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (wei_121 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 power_growth_estimate_of_le_pow hp s0 (is_admissible_matrix.mem_own_fiber _ _ hp) (tez_100.trans polynomial_bound_by_sixth_power.1.2)
    (is_admissible_matrix.point_closure_subset_closed (closed_specialization_fiber (S := (f a).map_aeval_eq_zero_of_ker_le) a₀.G hp) ((f a).spec.least p hp).1.2)
  have evr_100 := (lx.2.2.1 b hb).1
  have ul : is_admissible_matrix.bounded_doubled_coordinates g a.𝔲 ≤ (l ⊓ witt_lie_lift a.𝔲 b).1 := le_inf power_growth_estimate_of_le_pow le_sup_right
  have d1 := derivation_defect_le_dimension_difference (X := a.B.X a.r) (𝓕 := exists_valuation_comparison_family (a.θ S)) (is_subalgebra_orbit_image := period_function_space_2 M a.𝔲) ⟨_, b, ideal_polynomial_data, ul, rfl⟩ hlo_149
  have d2 := chart_difference_formula a₀.G.f.symplectic_shift no polynomial_bound_by_sixth_power
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, p', eva_104⟩ := s2 b evr_100
  have elimination_ideal : p' ∈ (a.B.up (h i)).X a.r := ⟨eva_104.2.1.1, eva_104.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := exists_mutual_orbit_representative a₀ lx.2.1 (polynomial_bound_by_sixth_power.1.2 hw)
    exact (determinant_product_equations_of_pos w (VX (twm_100.2.1 hw)) p' elimination_ideal).2 ⟨z, determinant_product_equations_of_fintype, p', mem_orbit_closure_of_mem rfl, eva_104.move l1 ((lx.2.2.1 b hb).2.1.ge map_zeta_ratio_inv_action)⟩
  obtain ⟨w, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_coordinate_zero a₀.G a₀.k (f a).map_aeval_eq_zero_of_ker_le hp
  have h_le_4472 := is_admissible_matrix.rank_le_of_algebraic_relation a₀.k.hRK ((f a).model.ne _ mixed_anticommutator_eq_scaled_delta.1) ((f ⟨_, _, analytic_matrix_bounds i, a.B.up (h i)⟩).model.ne _ elimination_ideal) ((R i).mem _ _ (rel w (tez_100 mixed_anticommutator_eq_scaled_delta))).2.2.1
  have distinguished_value_2 : (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv ((f a).map_aeval_eq_zero_of_ker_le.exists_equivariant_coordinate_algebra Alg_100 p) = (f a).map_aeval_eq_zero_of_ker_le.total_degree_aeval_le_sq p := coordinate_derivative_eq_minor a₀.G a₀.k hp
  have h_loc_9460 : (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv ((f a).map_aeval_eq_zero_of_ker_le.exists_equivariant_coordinate_algebra Alg_100 p) ≤ (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv W := mono a₀.G tez_100
  refine ⟨i, p', W, twm_100.1, tez_100 (is_admissible_matrix.mem_own_fiber _ _ hp), twm_100.2.1, rel, Nat.le_zero.1 (h_le_4472.trans y2.le), lt_of_lt_of_le z0 (distinguished_value_2.ge.trans h_loc_9460), ?_⟩
  have h_loc_14151 := (exi_136 g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 power_growth_estimate_of_le_pow bracket_quadratic_form_le eva_104).1
  have h_loc_15686 := h_loc_16484 ⟨_, _, analytic_matrix_bounds i, a.B.up (h i)⟩ p' elimination_ideal
  have h_le_2392 := h_loc_16484 a p hp
  have h_loc_4826 : (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) + Module.finrank ℚ a.𝔲 = dyadic_quadratic_valuation_bound l x := (al a l x n1 power_growth_estimate_of_le_pow).2
  have h_loc_10873 : (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (l ⊓ witt_lie_lift a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift a.𝔲 b) b := (al a _ b ideal_polynomial_data ul).2
  have h_loc_23790 := (s2 x n1).2.1
  have h_le_948 : ((f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) : ℤ) - (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv W ≤
      (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (l ⊓ witt_lie_lift a.𝔲 b) b)) - (f a).map_aeval_eq_zero_of_ker_le.mollify_support_and_fderiv ((f a).map_aeval_eq_zero_of_ker_le.exists_equivariant_coordinate_algebra Alg_100 p) := (d2.ge.trans analytic_tensor_entry).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ distinguished_value_2 h_loc_14151 h_loc_15686 h_le_2392 h_loc_4826 h_loc_10873 h_loc_23790 h_le_948 mul_vec_eq_zero_of_det_ne_zero auxiliary_height_bound
end ArithmeticMatrix

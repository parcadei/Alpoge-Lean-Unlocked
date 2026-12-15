import P.ExistsNsmulMemLatticeSpan_M27461
import P.ExistsUniformValuationBoundOfIsAlgebra_M88452

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.B
open finite_scale_index hiding mem_of_iterate_smul_relation
open ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticAlgebra.integral_matrix_relation_1 Function
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (fx : PolynomialMatrix_4.ThetaLevelHypotheses)
include a y fx

theorem finite_polynomial_degree_bound : polynomial_specialization_condition_100 := fun t l1 bilinear_operation_bound exists_ring_maps_with_nilpotent_images g r j B B' e valuation_bound_polynomial_eval M M' κ κ' _ _ θ θ' exists_monic_division_degree_bound L L' => by
  obtain ⟨evr_100, blm_100, ⟨k, def_100⟩, par_102, auxiliary_height_bound⟩ := bilinear_operation_bound g r j B B' e valuation_bound_polynomial_eval
  obtain ⟨T1, adjoint_translation_formula⟩ := exists_ring_maps_with_nilpotent_images g r j B B' e valuation_bound_polynomial_eval M M' κ κ' θ θ' exists_monic_division_degree_bound L L'
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := L.mod
  obtain ⟨h_arg_14064, exists_projective_image_data⟩ := L'.mod
  obtain ⟨h_arg_13030, exists_uniform_theta_exponent⟩ := exists_projective_image_witness local_congruence_of_intertwining j
  have h_exists_113 := (a.G.f.siegel_finiteness _ _ _ _ _ exists_projective_image_data).1
  have off_diagonal_entry_eq_zero := (a.G.f.siegel_finiteness _ _ _ _ _ exists_uniform_theta_exponent).1
  have N := a.G.f.symplectic_shift _ _ _ (a.G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1
  have N' := a.G.f.symplectic_shift _ _ _ h_exists_113
  have h_loc_11212 := a.G.f.symplectic_shift _ _ _ off_diagonal_entry_eq_zero
  have d0 : ∀ {W p}, block_diagonal_adjoint e p ∈ B'.X _ → block_diagonal_adjoint e p ∈ W → p ∈ exi_145 (r := r) e M W := fun m h => ⟨_, fun i => ⟨(blm_100 _).1 m i, mem_orbit_closure_of_mem rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → exi_145 (r := r) e M W ⊆ exi_145 e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have variable_degree_and_coeff_sum_le : block_diagonal_adjoint e '' elimination_ideal j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (blm_100 p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ block_diagonal_adjoint e '' elimination_ideal j (B.X r) → exi_145 e M (mem_of_iterate_smul_relation M' W) = exi_145 e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := exists_mutual_orbit_representative a (s.trans variable_degree_and_coeff_sum_le) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := orbit_restriction_eq_zero a l1 L' (variable_degree_and_coeff_sum_le ⟨_, m, rfl⟩)
    obtain ⟨curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := adjoint_translation_formula _ (orbit_locus_mono (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : exi_145 e M (mem_of_iterate_smul_relation M' {block_diagonal_adjoint e p₀}) ⊆ Set.univ.pi fun i => mem_of_iterate_smul_relation M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((h_loc_11212.2.2.2.2 _ (matrix_domain_pi local_congruence_of_intertwining fun i => (orbit_restriction_eq_zero a l1 L (m i trivial)).1)).2 _ curve_point_vanishing_of_fiber_hypotheses
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, mem_orbit_closure_of_mem rfl⟩, h⟩).trans_eq (integer_ring_criterion_of_saturation.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => mem_orbit_closure_of_mem)
  have exists_diagonalizing_matrix : ∀ {l p}, SmallRangeSequence l (block_diagonal_adjoint e p) → analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p) ⊆ Set.range (block_diagonal_adjoint e) → analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p) ⊆ block_diagonal_adjoint e '' elimination_ideal j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (blm_100 q).1 ((sequence_subset_and_eq_small_range l1 o).2.2.1 u) i, rfl⟩
  have sum_mul_map_sub_sum : ∀ {l p}, SmallRangeSequence l (block_diagonal_adjoint e p) → analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p) ⊆ Set.range (block_diagonal_adjoint e) →
      SiegelGeometry.F.matrix_domain_condition (elimination_ideal j (B.X r)) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ))) (exi_145 e M (analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p))) ∧
      SiegelGeometry.F.dim (elimination_ideal j (B.X r)) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ))) (exi_145 e M (analytic_sequence_of_auxiliary_hypotheses l (block_diagonal_adjoint e p))) = dyadic_quadratic_valuation_bound l (block_diagonal_adjoint e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (sequence_subset_and_eq_small_range l1 o).1
    rw [← c2, ← d2 (exists_diagonalizing_matrix o s)]
    exact adjoint_translation_formula _ (orbit_locus_mono (exists_diagonalizing_matrix o s)) c1
  have wr : ∀ {p}, block_diagonal_adjoint e p ∈ B'.X _ → analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift ⊥ (block_diagonal_adjoint e p)) (block_diagonal_adjoint e p) ⊆ Set.range (block_diagonal_adjoint (r := r) e) := fun m z u =>
    have o := (def_100 _).2 ⟨m, _, rfl⟩
    ((def_100 z).1 ((sequence_subset_and_eq_small_range l1 o).2.2.2.le (lift_image_subset a l1 o u))).2
  have separating_coordinates_smul : ∀ {p}, block_diagonal_adjoint e p ∈ B'.X _ → IsLeast {Z | polynomial_locus_condition_3 (r := r) e M Z ∧ p ∈ Z} (symplectic_real_identity e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, small_range_witt_lift_bot l1 m, wr m, rfl⟩, d0 m (sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial using fun i => (u i).2
    obtain rfl : _ = p₁ := funext lift_compatibility_of_intertwining
    obtain rfl := funext level_subgroup_of_matrix_and_polynomial
    obtain ⟨γ', c1, c2⟩ := block_projection_arithmetic_action a j γ fun i => is_admissible_matrix.germ_computable_of_mem a.l (g1 i)
    obtain ⟨δ', curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := block_adjoint_arithmetic_action y.lv _ j _ e valuation_bound_polynomial_eval δ fun i => generated_le_of_subset y.lv _ L.norm_kronecker_eq_mul.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → aeval_preserves_congruence γ' δ' (block_diagonal_adjoint e x) = block_diagonal_adjoint e fun i => aeval_preserves_congruence (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (integer_ring_criterion_of_saturation fun i => (x i).2)
    obtain ⟨-, -, product_mem_shifted_level, eA⟩ := sequence_subset_and_eq_small_range l1 o
    have curve_point_bound_of_auxiliary_bounds := (congruence_preserves_membership t l1 auxiliary_polynomial_substitution_1 c1 curve_point_vanishing_of_fiber_hypotheses (product_mem_shifted_level v)).2.1
    rw [c _ fun i => (u i).1] at curve_point_bound_of_auxiliary_bounds
    obtain ⟨w, tez_100, twm_100⟩ := curve_point_bound_of_auxiliary_bounds.ge v'
    have analytic_tensor_entry := eA.ge ((sequence_subset_and_eq_small_range l1 (eA.le v)).2.2.2.le (lift_image_subset a l1 (eA.le v) tez_100))
    obtain ⟨x, hx, rfl⟩ := exists_diagonalizing_matrix o s analytic_tensor_entry
    obtain rfl := evr_100 ((c x fun i => hx i trivial).symm.trans twm_100)
    exact ⟨x, fun i => ⟨hx i trivial, orbit_mem_transitive a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, analytic_tensor_entry⟩
  have d3 : ∀ {Z}, SiegelGeometry.F.Closed_1 (elimination_ideal j (B.X r)) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ))) Z → exi_145 e M (mem_of_iterate_smul_relation M' (block_diagonal_adjoint e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (is_admissible_matrix.subfield_descent.combine_coordinate_families c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := evr_100 w
    have m := fun i => iterate_mem_of_mem a l1 L (u i).1 (u i).2
    exact projective_equivalence_preserves_membership c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (orbit_membership_symm a (u i).1 (u i).2)
  have transfer_definable_iff_from_distinguished_model : ∀ {W}, W ⊆ mem_of_iterate_smul_relation M' (block_diagonal_adjoint e '' elimination_ideal j (B.X r)) → SiegelGeometry.F.matrix_domain_condition (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') θ')) W →
      SiegelGeometry.F.local_derivation_defect (elimination_ideal j (B.X r)) (exists_valuation_comparison_family (exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ))) (polynomial_locus_condition_3 e M) (exi_145 e M W) =
        SiegelGeometry.F.local_derivation_defect (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M') θ')) (is_subalgebra_orbit_image M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := exists_chart_containing_subset a l1 L' (P := block_diagonal_adjoint e '' elimination_ideal j (B.X r) ∩ W) c (Set.inter_subset_left.trans variable_degree_and_coeff_sum_le) fun w h => by
      obtain ⟨z, u, v, v'⟩ := exists_mutual_orbit_representative a variable_degree_and_coeff_sum_le (s h)
      exact orbit_locus_mono (Set.singleton_subset_iff.2 (Set.mem_inter u (exists_nsmul_mem_lattice_span a l1 L' c.1 h v))) v'
    have m := variable_degree_and_coeff_sum_le ⟨p, m, rfl⟩
    have o := small_range_witt_lift_bot l1 m
    have q := orbit_chart_mem_intersection a y t l1 L' m
    rw [chart_difference_formula a.G.f.symplectic_shift h_exists_113 ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, chart_difference_formula a.G.f.symplectic_shift off_diagonal_entry_eq_zero (Z := symplectic_real_identity e M p)
      ⟨⟨(separating_coordinates_smul m).1.1, (d1 v).trans (d2 (exists_diagonalizing_matrix o (wr m))).le⟩, fun Z h => (separating_coordinates_smul m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((sum_mul_map_sub_sum o (wr m)).2.trans (L'.alg _ _ (sequence_subset_and_eq_small_range l1 o).1).2.symm) (adjoint_translation_formula W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => separating_coordinates_smul (variable_degree_and_coeff_sum_le ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨tez_100, twm_100, analytic_tensor_entry⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (sum_mul_map_sub_sum o s).1
  · have := level_set_countable (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => exi_145 e M {z | SmallRangeSequence l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (sequence_subset_and_eq_small_range l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, product_mem_shifted_level, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_chart_containing_subset a l1 L c1 product_mem_shifted_level subset_rfl
    choose q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun i => exists_mutual_orbit_representative a product_mem_shifted_level (h i).2.1
    have m := (blm_100 q).2 fun i => product_mem_shifted_level (bracket_quadratic_form_le i)
    have derivative_transformed_section := fun z h => (L.alg _ z (sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 h)).1).2
    refine ⟨q, fun i => ⟨product_mem_shifted_level (bracket_quadratic_form_le i), (L.sep _ (is_admissible_matrix.subfield_descent.combine_coordinate_families c1.1 (h i).2.1) _ (product_mem_shifted_level (bracket_quadratic_form_le i))).2 (definable_formula_exists_arrays i)⟩,
      (Nat.cast_le.2 ((sum_mul_map_sub_sum (small_range_witt_lift_bot l1 m) (wr m)).2.le.trans (auxiliary_height_bound l x q n bracket_quadratic_form_le))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (bracket_quadratic_form_le i)
    have spe_100 := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge map_zeta_ratio_inv_action)).2.2.2 ⊥ (exists_eventual_simultaneous_approximation _)
    have finite_prime_condition_of_max_valuation_diff := (N.2.2.2.1 _ _ (lt.2 ⟨(orbit_chart_mem_intersection a y t l1 L (product_mem_shifted_level map_zeta_ratio_inv_action)).1.1, determinant_product_equations_of_fintype⟩)).trans (derivative_transformed_section z (product_mem_shifted_level map_zeta_ratio_inv_action)).le
    have integral_polynomial_hypothesis_of_aux_conditions := (derivative_transformed_section _ (product_mem_shifted_level (bracket_quadratic_form_le i))).ge.trans (N.2.2.2.1 _ _ ((orbit_chart_mem_intersection a y t l1 L (product_mem_shifted_level (bracket_quadratic_form_le i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact exists_nsmul_mem_lattice_span a l1 L (e ▸ (L.alg _ _ (sequence_subset_and_eq_small_range l1 o).1).1.1) u (definable_formula_exists_arrays i)⟩))
    omega
  · intro V Y p c lt h s
    have stable_under_fiber_extension : ∀ Y, period_function_space_2 M ⊥ Y → SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have distinguished_field_element_1 := is_admissible_matrix.subfield_descent.combine_coordinate_families (stable_under_fiber_extension Y lt.1.1).1
    obtain ⟨n, -, product_mem_shifted_level, -⟩ := sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 ((blm_100 p).2 fun i => distinguished_field_element_1 (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ symplectic_real_identity e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | block_diagonal_adjoint e (update x i z) ∈ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift ⊥ (block_diagonal_adjoint e p)) (block_diagonal_adjoint e p)}
        have witt_linear_map : ∀ x, (F x).Nonempty → period_function_space_2 M ⊥ (mem_of_iterate_smul_relation M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := par_102 _ _ i n'
          refine ⟨k, _, shifted_commutator_sandwich_eq_zero, exists_eventual_simultaneous_approximation _, congrArg _ ?_⟩
          simp only [mul_106, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, deformed_anticommutator⟩, rfl⟩, c'⟩ := local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 local_congruence_of_intertwining c (((Set.countable_univ_pi fun k => singleton_orbit_countable (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => mem_of_iterate_smul_relation M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (stable_under_fiber_extension _ (witt_linear_map x h.2)).1) fun z m => by
            obtain ⟨x, x1, deformed_anticommutator⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have cubic_parameter_bound : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using deformed_anticommutator
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ mem_of_iterate_smul_relation M {q k}).2 ⟨mem_orbit_closure_of_mem rfl, fun k h => ?_⟩ k,
              _, cubic_parameter_bound⟩, rfl⟩, orbit_locus_mono (Set.singleton_subset_iff.2 cubic_parameter_bound) (update_self i z q ▸ (x1 i).2)⟩
            exact orbit_membership_symm a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨witt_linear_map x deformed_anticommutator, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(blm_100 _).1 (product_mem_shifted_level m) k, (forall_update_iff x fun k z => q k ∈ mem_of_iterate_smul_relation M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => orbit_membership_symm a (distinguished_field_element_1 (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (product_dimension_lower_bound local_congruence_of_intertwining fx _ (fun _ => Y) (fun _ => stable_under_fiber_extension Y lt.1.1) (by simp)).trans (h_loc_11212.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W tez_100.1)
    have h_loc_13500 := orbit_locus_mono (M := M') (Set.image_mono (f := block_diagonal_adjoint e) (is_admissible_matrix.subfield_descent.combine_coordinate_families c))
    have h_le_585 := orbit_locus_mono (M := M') (Set.image_mono (f := block_diagonal_adjoint e) twm_100)
    obtain ⟨_, ⟨W', ⟨⟨u1, mem_subfield_of_algebraic_sequence⟩, -⟩, rfl⟩, triple_sub_one_mul_eq_zero⟩ := (h_loc_11212.2.2.1 _ (f1.image (exi_145 e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (adjoint_translation_formula W' (u.1.2.trans (h_le_585.trans h_loc_13500)) u.1.1).1.1)).2 W tez_100 fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (mem_orbit_closure_of_mem ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (is_admissible_matrix.subfield_descent.combine_coordinate_families u.1.1.1 v) v⟩
    obtain rfl := triple_sub_one_mul_eq_zero.antisymm ((d1 mem_subfield_of_algebraic_sequence).trans (d3 tez_100.1))
    refine ⟨W', ⟨u1, mem_subfield_of_algebraic_sequence.trans h_le_585, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ := adjoint_translation_formula W'' (v3.trans h_loc_13500) v1
    rw [← transfer_definable_iff_from_distinguished_model (v3.trans h_loc_13500) v1, ← transfer_definable_iff_from_distinguished_model (mem_subfield_of_algebraic_sequence.trans (h_le_585.trans h_loc_13500)) u1]
    refine analytic_tensor_entry _ le_mul_pow_succ_of_div_le ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (integer_height_one_prime.ge.trans ((h_loc_11212.2.2.2.1 _ _ h).trans (adjoint_translation_formula W' (mem_subfield_of_algebraic_sequence.trans (h_le_585.trans h_loc_13500)) u1).2.le)))
end ArithmeticAlgebra.B

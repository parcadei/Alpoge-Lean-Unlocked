import P.ExistsBalancingAutomorphism_M31208

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem rank_option_coordinates (hR : weierstrass_rational_function_3) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    exi_111 F.Alg_100 (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have frame_residual : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.Alg_100 _ _ frame_residual frame_residual).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have ist_101 : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨ist_101, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.Alg_100 κ := h.algebraicClosure
    simpa using this

theorem valuation_extension_of_matrix_hypotheses (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) : valuation_extension_assumption := by
  intro g
  refine ThresholdIndexedPath.mono (b.analytic_number_field_condition g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n h_arg_533 D' κ hu shifted_commutator_sandwich_eq_zero K w mul_106 scaled_product_le_scaled_sq connected_invariant_open_comparison hw
  choose ρ hρ using bounded_reduction_comp (r := r) (n := n)
  choose ι h_loc_21267 ι2 using exists_reduction_factorization (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : analytic_index_space (r + n)),
      ∏ j, ex ((exi_110 o (Fin.natAdd r j) : ℂ) * (w k j * exi_110 o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases reduction_eq_zero_or_one o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have homogeneous_relation_matrix : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ w : Fin n → ℂ, exists_map_of_aeval_eq_zero_iff T w ∈ theta_coordinate_value_pow_four_transform g (r + n) := fun T hT w =>
    (elliptic_parameter_and_semisimple l (pull_preserves_transform l (adjoin_right_coordinate_eq_one r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K scaled_product_le_scaled_sq k i.1, fun T hT => ⟨homogeneous_relation_matrix T hT _, fun i =>
    finite_relations_of_coordinate_agreement l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → IteratedIdealBounds (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have deriv_adjoint_exponential : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (E j)) := fun w => by
    ext a a'
    simp only [E, exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(cast_add_ne_nat_add_1 _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have even_coordinate_form : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have affine_product_remainder_le : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ adjoin_right_coordinate_eq_one r n * S * (adjoin_right_coordinate_eq_one r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ adjoin_right_coordinate_eq_one r n * S * (adjoin_right_coordinate_eq_one r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [projection_mul_transpose_eq_submatrix (right_coordinate_apply n)]; ext a a'; simp [E, single_apply, (cast_add_ne_nat_add_1 _ _).symm]
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := pull_preserves_transform l (adjoin_right_coordinate_eq_one r n) hT
  have exists_preimage_of_mem_degree_zero := (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := homogeneous_relation_matrix T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.adm_100 g r M c 𝒯 hg).off T hT).2 none
    have frame_residual : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have h_mem_2070 : ∀ j, κ j ∈ exists_bounded_conjugate_fields F.Alg_100 (D'.θ (exists_map_of_aeval_eq_zero_iff T (w k'))) := fun j => by
      let o : analytic_index_space (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, exi_110 o (Fin.castAdd n i) = exi_110 none i := fun i => by simp [o, exi_110, cast_add_ne_nat_add_1]
      have := coefficient_ratio_mem_theta_field D' F.Alg_100 hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), quadratic_form_initial_block (right_coordinate_apply n), quadratic_form_initial_block (right_coordinate_apply n)]
          simp only [v1]; rfl⟩
      simp only [exi_136, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [finite_relations_of_coordinate_agreement l b.hB1 hT _ v1, finite_relations_of_coordinate_agreement l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, exi_110, h, ex]) (by simp)] at this
      have e1 : exi_110 o (Fin.natAdd r j) = 1 := by simp [o, exi_110]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [exi_110, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have multiindex_coefficient : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : exists_bounded_conjugate_fields F.Alg_100 (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have h_ne_zero_319 : ∀ j, κ j ∈ K₀ := fun j => by
      have := map_rat_mem_of_inv_nat_mem F.Alg_100 (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have mem_102 : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (algebraic_closure_le_factor_field K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact multiindex_coefficient K scaled_product_le_scaled_sq _ _))
    have r1 := (k.hRK _ _ F.Alg_100 _ _ frame_residual (D'.eval_ne_zero_iff_eventually hX)).2.1
    have r2 := (k.hRK _ _ F.Alg_100 _ _ (D'.eval_ne_zero_iff_eventually hX) frame_residual).2.2.1.1 fun o o' => is_algebraic_of_mem_intermediate_field (multiindex_coefficient _ h_mem_2070 _ _)
    have add_le_mul_add_div : exi_111 K₀ (D.θ T) ≤ exi_111 K₀ (D'.θ (exists_map_of_aeval_eq_zero_iff T (w k'))) := rank_le_of_algebraic_relation k.hRK (D'.eval_ne_zero_iff_eventually hX) (D.eval_ne_zero_iff_eventually hT) fun i i' => by
      have := coefficient_ratio_mem_theta_field D' K₀ hX (reindex_monomial_relation (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [quadratic_form_initial_block (right_coordinate_apply n)]; simp only [h_loc_21267]⟩) (D.hom i' i))
      have e : ∀ x : is_admissible_complex_matrix g r M, co M (exists_map_of_aeval_eq_zero_iff T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [finite_relations_of_coordinate_agreement l b.hB1 hT _ (h_loc_21267 x.1)]; simp [ι2, ex]
      simp only [map_matrix_coefficient, e] at this
      exact is_algebraic_of_mem_intermediate_field this
    have mul_pow_add_sq_le : exi_111 K₀ (D'.θ (exists_map_of_aeval_eq_zero_iff T (w k'))) ≤ exi_111 K₀ (D.θ T) := rank_le_of_algebraic_relation k.hRK (D.eval_ne_zero_iff_eventually hT) (D'.eval_ne_zero_iff_eventually hX) fun i i' => by
      have := coefficient_ratio_mem_theta_field D K₀ hT (reindex_monomial_relation (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [quadratic_form_initial_block (right_coordinate_apply n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (exists_map_of_aeval_eq_zero_iff T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => finite_relations_of_coordinate_agreement l b.hB1 hT _ (hρ x.1) x.2
      have conjugate_field_at : ∀ β, exi_136 (fun x : is_admissible_complex_matrix g (r + n) M => ∏ j, ex ((exi_110 x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * exi_110 x.1 (Fin.natAdd r j)) / 2)) β ∈ exists_bounded_conjugate_fields K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ exists_bounded_conjugate_fields K₀ _) (tm K₀ h_ne_zero_319 k' x.1)) _
      simp only [map_matrix_coefficient] at this
      refine is_algebraic_of_mem_intermediate_field ?_
      change exi_136 _ _ / exi_136 _ _ ∈ _
      rw [e, monomial_mul_negative_part, monomial_mul_negative_part, mul_div_mul_comm]
      exact mul_mem this (div_mem (conjugate_field_at _) (conjugate_field_at _))
    have polynomial_comparison := ((k.hRK _ _ K₀ _ _ (D.eval_ne_zero_iff_eventually hT) (D.eval_ne_zero_iff_eventually hT)).2.2.2 K mem_102).2 fun t ht =>
      is_algebraic_of_subalgebra_inclusion (Subfield.closure_le.2 (Set.range_subset_iff.2 h_ne_zero_319)) (connected_invariant_open_comparison t ht)
    have diff_integral_of_matrix_bounds : D'.total_degree_aeval_le_sq (exists_map_of_aeval_eq_zero_iff T (w k')) = exi_111 F.Alg_100 (D'.θ (exists_map_of_aeval_eq_zero_iff T (w k'))) :=
      (((b.group_admissibility g (r + n) M c 𝒯 hg h_arg_533 D').2.1 F.Alg_100).2.2 _ hX).2.2.1 inferInstance
    rw [rank_option_coordinates k.hRK shifted_commutator_sandwich_eq_zero, hK₀] at r1
    omega
  · obtain ⟨-, bracket_quadratic_form_le, -, -, definable_formula_exists_arrays⟩ := (l.matrix_module_condition_1 g r (r + n) (adjoin_right_coordinate_eq_one r n)).1 T hT
    obtain ⟨eva_104, -, definable_exists_finite_coefficient_data⟩ := definable_formula_exists_arrays _ (exists_preimage_of_mem_degree_zero.exists_spanning_field_generators l)
    have normal_level_polynomial_bound := definable_exists_finite_coefficient_data ⊥ ((first_factor_comparison bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ((l.module_condition_1 g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (affine_product_remainder_le S hS).1
    obtain ⟨s1, s2⟩ := ((l.analytic_continuity_2 g (r + n) _ _ u1).2.2.2.1 _ eva_104).2.2.2.2 fun A hA => le_normalizer_of_rational_blocks l _ (eva_104.2.1 A hA)
    have vector_submodule_of_matrix : SmallRangeSequence (bounded_doubled_coordinates g (Submodule.span ℚ (Set.range E)) ⊔ exi_101 (adjoin_right_coordinate_eq_one r n) (witt_lie_lift 𝔲 T)) (pull (adjoin_right_coordinate_eq_one r n) T) :=
      ((l.module_condition_1 g (r + n)).2.2 _ p1).1.up (bracket_quadratic_form_le.le.trans ((annihilator_bound_mono_2 _ le_sup_left).trans le_sup_right)) s1.2.1
    have differential_field_condition_11 : SmallRangeSequence _ (exists_map_of_aeval_eq_zero_iff T (w k')) := vector_submodule_of_matrix.mem_auxiliary_sequence_of_small_range.1 (auxiliary_set_mono le_sup_left _ (by
      rw [triple_sub_one_mul_eq_zero]
      refine ⟨_, ?_, rfl⟩
      rw [deriv_adjoint_exponential]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]⟩)))
    have m1 := dyadic_bound_mono (sup_le (differential_field_condition_11.transform_subobject_le_lie l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.scalar_field_condition g (r + n)).2.2.1 h_arg_533 A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ witt_lie_lift 𝔲 T)
        (((l.scalar_field_condition g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          witt_lie_lift h_arg_533 (exists_map_of_aeval_eq_zero_iff T (w k')) ≤ _) (exists_map_of_aeval_eq_zero_iff T (w k'))
    have dot_product_singleton_words := vector_submodule_of_matrix.twice_valuation_bound_eq_lift_add_finrank l differential_field_condition_11
    rw [mem_subfield_of_algebraic_sequence, even_coordinate_form] at s2
    exact m1.trans (dot_product_singleton_words.le.trans (by omega))
  · obtain ⟨k', hk⟩ := witt_transform_of_linear_independent G l p1 D'.symm E (linear_independent_log_lifts shifted_commutator_sandwich_eq_zero hw) fun k => by rw [← deriv_adjoint_exponential]; exact isSymm_diagonal _
    rw [← deriv_adjoint_exponential] at hk
    have hX := homogeneous_relation_matrix T hT (w k')
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := elliptic_parameter_and_semisimple l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (adjoin_right_coordinate_eq_one r n)ᵀ (exists_map_of_aeval_eq_zero_iff T (w k')) = T := by
      have e1 : exists_positive_trace_ratio (adjoin_right_coordinate_eq_one r n)ᵀ = (exists_positive_trace_ratio (adjoin_right_coordinate_eq_one r n))ᵀ := rfl
      have e2 : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (adjoin_right_coordinate_eq_one r n))ᵀ = (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (adjoin_right_coordinate_eq_one r n)))ᵀ := rfl
      have spe_100 : (diagonal (Fin.addCases (fun _ => 0) (w k')) : WittCoordinateLift (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, exists_map_of_aeval_eq_zero_iff, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, e1, e2, transpose_transpose, Matrix.mul_assoc (elliptic_quotient_parameter T), mul_transpose_eq_one (coordinate_projection_apply n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, orthogonal_conjugation_cancel (transpose_inclusion_apply n), projection_mul_transpose_eq_submatrix (transpose_inclusion_apply n), spe_100, add_zero]
      exact ((l.continuous_group_condition g r).1 T hT).1
    obtain ⟨-, bracket_quadratic_form_le, -, -, definable_formula_exists_arrays⟩ := (l.matrix_module_condition_1 g (r + n) r (adjoin_right_coordinate_eq_one r n)ᵀ).1 _ hX
    have definable_exists_finite_coefficient_data := (definable_formula_exists_arrays _ ((((l.module_condition_1 g (r + n)).2.2 _ hX).2.2.2.2.2 h_arg_533 D'.symm).1.exists_spanning_field_generators l)).2.2 _ hk fun S hS => (affine_product_remainder_le S hS).2
    rw [back] at bracket_quadratic_form_le definable_exists_finite_coefficient_data
    have m1 := dyadic_bound_mono (sup_le (bracket_quadratic_form_le.le.trans (annihilator_bound_mono_2 _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.scalar_field_condition g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ witt_lie_lift h_arg_533 _)
        (((l.scalar_field_condition g (r + n)).2.2.1 h_arg_533 _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, orthogonal_conjugation_cancel (right_coordinate_apply n)]⟩) :
          witt_lie_lift 𝔲 T ≤ exi_101 (adjoin_right_coordinate_eq_one r n)ᵀ (witt_lie_lift h_arg_533 (exists_map_of_aeval_eq_zero_iff T (w k')))) T
    rw [even_coordinate_form] at definable_exists_finite_coefficient_data
    exact ⟨k', (Nat.add_le_add_right m1 n).trans definable_exists_finite_coefficient_data⟩
end is_admissible_matrix

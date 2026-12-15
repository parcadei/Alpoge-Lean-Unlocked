import P.ExistsChartForParameterFiber_M80341

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top.IntegralPolynomialMatrices
open MvPolynomial Module Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.descends_to_subfield
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Alg_100)

variable {D D' : IsHypersurfacePresentation} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : complex_coordinate_condition D'.n ℝ}
theorem lattice_product_comparison (fib : analytic_continuation_hypothesis_1) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (pd : matrix_function_bound) (lp : analytic_polynomial_condition_17) (canonical_height_estimate : even_theta_number_field_differential_condition) (sp : tagged_matrix_inverse_separation_condition) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (exists_common_valuation_denominator : ad D'.L ℝ z * exists_positive_trace_ratio α = 0 ∧ D'.aev_100 (D'.subobject_of_weighted_submodule z) = ⊥) (mem : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : BoundedLieFiltration) η, FiniteDimensional ℚ k → 0 ≤ η → finite_place_sum k η (C.θ 3 y) → ∃ k' : BoundedLieFiltration, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ finite_place_sum k' (c * (η + 1)) (C'.θ 3 (exists_positive_trace_ratio α *ᵥ y + z)) := by
  obtain ⟨E, e, valuation_bound_polynomial_eval⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, transfer_invariant_valuation_predicate⟩ := (canonical_height_estimate D D' E e valuation_bound_polynomial_eval).1 U α
  have h_loc_9297 := ((canonical_height_estimate D D' E e valuation_bound_polynomial_eval).2.2 U α G transfer_invariant_valuation_predicate).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩⟩
  obtain ⟨valuation_le_of_map_le, partial_derivative_relations⟩ := translated_lie_morphism_condition lie exists_common_valuation_denominator cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, transfer_definable_iff_from_distinguished_model⟩ := affine_lie_morphism_of_torsion_fixed D D' E e valuation_bound_polynomial_eval C C' 3 U α G y₁ _ three_pos dvd_rfl partial_derivative_relations transfer_invariant_valuation_predicate
  replace transfer_definable_iff_from_distinguished_model := transfer_definable_iff_from_distinguished_model cm valuation_le_of_map_le
  have f1 := exists_nearby_value_with_bounded_finset (z := z) e lp valuation_bound_polynomial_eval h_loc_9297 y₁
  have f2 : ∀ y ∈ D.X, thi_100 e y (exists_positive_trace_ratio α *ᵥ y + z) ∈ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul 3) (E.analytic_sequence_of_auxiliary_hypotheses G (thi_100 e y₁ (exists_positive_trace_ratio α *ᵥ y₁ + z))) := fun y hy => by
    refine local_approximation_bound.subset_group_saturation _ _ ⟨(valuation_bound_polynomial_eval.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [gluing_exception_measure, h_loc_9297, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul 3) (E.analytic_sequence_of_auxiliary_hypotheses G (thi_100 e y₁ (exists_positive_trace_ratio α *ᵥ y₁ + z))) = W at t2 transfer_definable_iff_from_distinguished_model f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, projection_eq_of_bracket_eq_zero⟩ : ∃ (π : complex_coordinate_condition E.n ℝ → complex_coordinate_condition D.n ℝ) (π' : complex_coordinate_condition E.n ℝ → complex_coordinate_condition D'.n ℝ), (∀ x x', π (thi_100 e x x') = x ∧
      π' (thi_100 e x x') = x') ∧ (∀ w, thi_100 e (π w) (π' w) = w) ∧
        exists_generators_with_coordinate_ratios e (C.θ 3) (C'.θ 3) = fun w => exists_combined_theta_data (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨frame_matrix_inl e x x', frame_right_apply e x x'⟩, frame_coordinates_reconstruct_vector e, theta_data_sum_decomposition e _ _⟩
  rw [projection_eq_of_bracket_eq_zero] at transfer_definable_iff_from_distinguished_model t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (valuation_bound_polynomial_eval.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := exists_quartic_duplication_matrix fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW transfer_definable_iff_from_distinguished_model fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (thi_100 e x x')).2 ⟨(valuation_bound_polynomial_eval.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem graded_family_intertwining (fib : analytic_continuation_hypothesis_1) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (pd : matrix_function_bound) (lp : analytic_polynomial_condition_17) (canonical_height_estimate : even_theta_number_field_differential_condition) (sp : tagged_matrix_inverse_separation_condition) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (exists_common_valuation_denominator : ad D'.L ℝ z * exists_positive_trace_ratio α = 0 ∧ D'.aev_100 (D'.subobject_of_weighted_submodule z) = ⊥) (mem : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.GeneratedFunctionAlgebra k' (exists_positive_trace_ratio α *ᵥ y + z) ∧ C'.arithmetic_point_condition k' (exists_positive_trace_ratio α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := lattice_product_comparison fib polynomial_continuity_condition_holds_1 pd lp canonical_height_estimate sp affine_lie_morphism_of_torsion_fixed C C' lie exists_common_valuation_denominator mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, coordinate_bound_of_growth, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', evr_100, blm_100, def_100, s', s1, par_102⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans evr_100, def_100.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, blm_100, evr_100 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(par_102 i).1, (par_102 i).2.1, fun σ => ((par_102 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (par_102 i).1 (par_102 j).1

theorem coefficient_bound_of_algebraic_independence (fib : analytic_continuation_hypothesis_1) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (pd : matrix_function_bound) (lp : analytic_polynomial_condition_17) (canonical_height_estimate : even_theta_number_field_differential_condition) (sp : tagged_matrix_inverse_separation_condition) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) : affine_lie_arithmetic_point_transfer :=
  fun _ _ C C' _ _ h => graded_family_intertwining fib polynomial_continuity_condition_holds_1 pd lp canonical_height_estimate sp affine_lie_morphism_of_torsion_fixed C C' h.lie h.exists_common_valuation_denominator h.mem

end finite_scale_index.Top.IntegralPolynomialMatrices

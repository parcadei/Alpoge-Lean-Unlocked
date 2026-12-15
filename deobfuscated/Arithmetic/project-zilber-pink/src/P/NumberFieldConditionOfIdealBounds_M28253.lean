import P.GenericPointDegreeComparison_M60635
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.DeterminantEquationsOfSpecialLinear_M71022
import P.IntermediateFieldDescent_M98796
import P.UniformPrimeMatrixOfIntegral_M31920
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K Filter
open finite_scale_index.RankedValueSpace.A hiding finsupp_weight_bound
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
theorem number_field_condition_of_ideal_bounds (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) : intermediate_field_condition_17 := by
  intro S fib _ exists_bounded_degree_coefficients _ fb red integral_prime_property_1 integral_prime_of_group_and_rationality associated_valuation subfield_bound_of_relation_witness integer_ring_analytic_bound hgt affine_relation_arithmetic_action van_200 D complexity_select_option congruent_up_to_unit_transfer g ζ z
  obtain ⟨c1, -, h1⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D _ g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, h5⟩ := integral_prime_property_1 D _ g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, abv_100⟩ := integral_prime_of_group_and_rationality D _ g complexity_select_option
  obtain ⟨c2, h2⟩ := hgt D g complexity_select_option (associated_valuation D complexity_select_option congruent_up_to_unit_transfer)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, m, h3⟩ := affine_relation_arithmetic_action g.toHomogeneousMonomialCircuit
  have admissible_polynomial_family_estimate := g.matrix_specialization_of_nonzero_coord.2.2.2
  have := admissible_polynomial_family_estimate.fin.2.1
  choose n recursive_bound_iff_norm_le c eval_eq_zero_of_aeval_eq_zero_of_indep r adjoin_image_eq_top_of_base_change h0 using fun a : integral_matrix_polynomial_bound.IntegerRingDomain (S.C D) g.s g.K₁ g.N₀ => PolynomialMethods.ArithmeticPolynomial_4.analytic_matrix_criterion (fib g.toHomogeneousMonomialCircuit a z)
  choose integer_ring_criterion_of_saturation h_le_4863 h4 using fun n => (van_200 n).ex
  obtain ⟨c₀, hc⟩ := PolynomialMethods.ArithmeticPolynomial_4.union_complexity_bound (S := (PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds g).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds ζ)))) admissible_polynomial_family_estimate.fin.1 (fun a => ((c a + c2 + 2) * (curve_point_vanishing_of_fiber_hypotheses + 1) + 1) * integer_ring_criterion_of_saturation (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation).factorial + 0) + 1 + curve_point_vanishing_of_fiber_hypotheses * c a) fun _ m => PolynomialMethods.ArithmeticPolynomial_4.normalized_inverse_of_mem_1 (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de evaluate_at => ?_⟩
  obtain ⟨a, map_tensor_action_1, x, F, o⟩ := admissible_polynomial_family_estimate.gen y i.1
  replace hc := hc ⟨a, map_tensor_action_1, rfl⟩
  obtain ⟨k', evr_100, blm_100, def_100, par_102⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := h2 a map_tensor_action_1 x y F k η U t B o i ho ge de evaluate_at
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, Λ, -, q0, eva_104⟩ := subfield_bound_of_relation_witness D g.toHomogeneousMonomialCircuit F y (zero_free_polydisc_zero_iff.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, exists_factorial_unit_threshold_of_std⟩ := g.hH.1.standard_determinant_equations
  have γ := (exists_factorial_unit_threshold_of_std _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have eta_pos := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have integral_base_of_positive_level := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast def_100 : _ ≤ (c a : ℝ) * _).trans (mul_le_pow_add_of_le_pow_1 t1 (d0 _) t2)
  obtain ⟨k₂, b, h_loc_7735, h_loc_22604, h_loc_17425, h_le_44, q', definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q bracket_quadratic_form_le blm_100 (exists_projective_image_witness t1 integral_base_of_positive_level (by omega))
    (fun l i j => tangent_size.le (l1 l i j) (exists_projective_image_witness t1 le_rfl (by omega))) (fun σ u z v => (exists_square_decomposition_of_quartic _).1 (integer_ring_analytic_bound D g complexity_select_option a map_tensor_action_1 x y F U t σ o ge
      (adjoin_image_eq_top_of_base_change a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (par_102 (some i)).1) z ((exists_square_decomposition_of_quartic z).2 v))) definable_formula_exists_arrays fun z => by
      rw [← exists_square_decomposition_of_quartic, ← eva_104]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.product_automorphism_of_fixed_vectors bracket_quadratic_form_le).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (curve_point_vanishing_of_fiber_hypotheses + (c a + 1)) := (by exact_mod_cast h_loc_17425 : _ ≤ (curve_point_vanishing_of_fiber_hypotheses : ℝ) * _).trans (mul_le_pow_add_of_le_pow_1 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ tangent_size (T ^ ((c a + c2 + 2) * (curve_point_vanishing_of_fiber_hypotheses + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_loc_7735 (par_102 i).1, tangent_size.le (par_102 i).2 (exists_projective_image_witness t1 (mul_le_pow_add_of_le_pow_1 t1 (by linarith) matrix_submodule_bound_combined) (by nlinarith))⟩, fun i => ⟨(h_le_44 i).1, tangent_size.le (h_le_44 i).2
      (exists_projective_image_witness t1 (pow_le_pow_mul_1 (by positivity) (generic_point_degree_comparison t1 (exists_projective_image_witness t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ curve_point_vanishing_of_fiber_hypotheses.le_succ))⟩⟩
  obtain ⟨r₀, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) h_loc_22604 (exists_projective_image_witness t1 integral_base_of_positive_level (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have pair_eq_code_of_equality := (c1 + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation).factorial_pos
  refine ⟨r₀ * _, _, exists_extension_matrix_data, mul_pos tendsto_inv_pow_at_top_zero pair_eq_code_of_equality, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (evr_100.trans h_loc_7735)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans h_loc_17425).trans ((Nat.mul_le_mul_left _ def_100).trans
      (mul_assoc curve_point_vanishing_of_fiber_hypotheses _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact exists_projective_image_witness t1 (generic_point_degree_comparison t1 (exists_projective_image_witness t1 (r1.trans (pow_le_pow_mul_1 (by positivity) (generic_point_degree_comparison t1 (exists_projective_image_witness t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (exists_projective_image_witness t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (mul_le_pow_add_of_le_pow_1 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl valuation_eq_uniformizer_pow_2 fx
  have l : c1 + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation < p := not_le.1 fun u => valuation_eq_uniformizer_pow_2 ((prod_vars_is_homogeneous.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := add_le_mul_add_div p e.v fun u => valuation_eq_uniformizer_pow_2 (u.mul_right _)
  have exists_alg_equiv_of_fixed_values := abv_100 p e rfl (by omega) 1
  simp only [pow_one] at exists_alg_equiv_of_fixed_values
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have combine_algebra_blocks : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.valuation_le_pow_of_mem_pow _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (level_correspondence_compatibility (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((exists_alg_equiv_of_fixed_values P).2 P' u).1 P Q' v).1 polynomial_eq_self, ((exists_alg_equiv_of_fixed_values P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) map_tensor_action_1 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (adjoin_image_eq_top_of_base_change a (A.comap x) fun i => combine_algebra_blocks (.inl (some i))) (growth_subalgebra_mono (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => combine_algebra_blocks (.inr i))) definable_exists_finite_coefficient_data)
    normal_level_polynomial_bound).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.product_automorphism_of_fixed_vectors (adjoin_range_comp_eq_top definable_exists_finite_coefficient_data)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((exists_square_decomposition_of_quartic w).trans (definable_determinant_product_equations w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.product_automorphism_of_fixed_vectors (adjoin_range_comp_eq_top definable_exists_finite_coefficient_data)).1).eq_iff
end finite_scale_index.PadicLieComparison.auxiliary_matrix_minor

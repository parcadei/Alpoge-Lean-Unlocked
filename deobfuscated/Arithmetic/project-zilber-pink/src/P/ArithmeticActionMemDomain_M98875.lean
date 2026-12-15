import P.IntermediateFieldOfPolynomialHypothese_M66530
import P.ExistsResidueSpecialization_M95536
import P.HomIntertwinesAd_M13423
import P.PairingRadicalEqZero_M95035
import P.OneMatrixAction_M12715
import P.WeightedMonomialMem_M37336
import P.AdMulResidueEqZero_M41786
import P.LieNormBound_M15518
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8 NumberFieldPolynomials_5
open W (GermExpressionBound aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2)

variable {D : IsHypersurfacePresentation}

theorem arithmetic_action_mem_domain {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) {y : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X :=
  induced_action_eq_arithmetic_action γ y ▸ (sum_imaginary_smul_eq h).2.2.2 y m
theorem map_preserves_trivial_kernel {α : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) {U : RootCorootAxioms D.n} (h : D.aev_100 U = ⊥) :
    D.aev_100 (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : RootCorootAxioms D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem arithmetic_action_preserves_matrix_condition {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) {x : complex_coordinate_condition D.n ℝ} (c : D.complex_matrix_function_condition x) : D.complex_matrix_function_condition (arithmeticAction_1 γ x) := by
  have a := sum_imaginary_smul_eq h
  obtain ⟨-, -, -, m, -⟩ := group_module_condition_2 D D (pairing_condition_of_abs_det_le γ) _ x a (lie_compatible_of_small_range (small_range_sequence_of_det c.1))
  refine ⟨arithmetic_action_mem_domain h c.1, ?_⟩
  rw [← induced_action_eq_arithmetic_action]
  change D.aev_100 (D.subobject_of_weighted_submodule (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ x)) = ⊥
  rw [m]
  exact map_preserves_trivial_kernel a c.2
theorem bracket_eq_zero_of_small_range {y : complex_coordinate_condition D.n ℝ} (c : D.complex_matrix_function_condition y) {U : RootCorootAxioms D.n} (a : D.SmallRangeSequence U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subobject_of_weighted_submodule y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.subobject_of_weighted_submodule y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have multiindex_coefficient : y ∈ derivation_residue_set (D.subobject_of_weighted_submodule y) := (small_range_sequence_of_det c.1).2.2
  have norm_bound_operator_action : ∀ b ∈ D.subobject_of_weighted_submodule y, ∀ b' ∈ D.subobject_of_weighted_submodule y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.subobject_of_weighted_submodule y, b ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    finite_scale_index.fib_100.MatrixNorm_1.perfect_field_map_eq_zero_imp (finite_scale_index.fib_100.MatrixNorm_1.centralizer_eq_zero_of_nonneg_killing c.1 (ad_mul_residue_eq_zero c.2 y multiindex_coefficient _ (rational_cast_mem_real_span m)) (by
      rw [finite_scale_index.fib_100.killing_pairing_ne_zero, local_approximation_bound.real_cast_bilinear_form, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.subobject_of_weighted_submodule y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have combine_algebra_blocks := hU b (le m) x hx
    refine z _ combine_algebra_blocks ?_
    rw [ad_skew_adjoint, norm_bound_operator_action b m _ combine_algebra_blocks, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have map_tensor_action_1 := hU x hx x' hx'
  refine z _ map_tensor_action_1 ?_
  rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap, s1 _ map_tensor_action_1 x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem height_bound_of_graded_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} {y : complex_coordinate_condition D.n ℝ} (s : HeightGrowthBounds D R) (sp : GermExpressionBound D R y) {α : transform_compatible D.n ℚ}
    (a : D.OrderedFamilyIso D α) (q : IteratedIdealBounds R α) (q' : IteratedIdealBounds R α⁻¹) : GermExpressionBound D (mem_succ_of_bounded_iteration F R) (aeval_eq_zero_iff_of_prime_relation α y) := by
  have exi_145 : ∀ β : transform_compatible D.n ℚ, IteratedIdealBounds R β → rational_matrix_bound_2 R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (exists_bounded_annihilator_rat (h i j)).1⟩
  refine is_adjoint_weight_basis.Int_101.germ_bound_of_dvd (is_adjoint_weight_basis.Int_101.germ_expression_bound_transform a (exi_145 α q) (exi_145 _ q') sp) ?_
  have definable_vector_combination := s.1
  have f1 : R.factorial ≤ A 1 R := trace_mul_nilpotent_eq_zero definable_vector_combination le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination f1 (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))
  have map_ring_bifiltration_exp_mul_exp : R * R.factorial ^ 2 ≤ A 3 R := exists_bounded_conjugate_cocharacter definable_vector_combination (polynomial_sum_range_bound le_rfl) (up f2)
  have lie_bracket_matrix_intertwine : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := exists_bounded_conjugate_cocharacter definable_vector_combination map_ring_bifiltration_exp_mul_exp (up f1)
  have e : F R ≤ mem_succ_of_bounded_iteration F R := auxiliary_value_le_iteration_bound g (j := 0) (by decide)
  exact (up lie_bracket_matrix_intertwine (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem exists_filtered_transform_of_reduction {F : ℕ → ℕ} (g : GradedFractionGenerators F) (red : PolynomialMethods.valuation_reduction_principle F) (is_semisimple_ad_of_commuting : prime_finset_condition_6.rel_101 F) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) {R : ℕ} {y : complex_coordinate_condition D.n ℝ}
    (s : HeightGrowthBounds D R) (sp : GermExpressionBound D R y) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, AdjointGeneratingTriple.FilteredCoefficientConditions D (mem_succ_of_bounded_iteration F R) (arithmeticAction_1 γ y) := by
  obtain ⟨exists_rational_intertwiner_of_weight_vanishing, height_growth_of_special_linear, N, hN, U, hA, hU, den⟩ := sp
  have distinguished_field_element_1 : y ∈ D.X := exists_rational_intertwiner_of_weight_vanishing.1
  have c : D.complex_matrix_function_condition y := ((polynomial_continuity_condition_holds_1 D).2.1 y distinguished_field_element_1).2 height_growth_of_special_linear
  have norm_bound_operator_action := bracket_eq_zero_of_small_range c hA hU
  obtain ⟨γ, hγ, pow_100⟩ := (red D R s).1 y distinguished_field_element_1
  have weighted_projectors_mul_inverse := algebraic_adjoin_of_dimension_gap hγ
  obtain ⟨h_arg_9404, -, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials canonical_heights group_module_condition_2 weighted_projectors_mul_inverse (lie_compatible_of_small_range hA)
  have den' := local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse den
  choose v wed_100 using fun i => den'.2 (Pi.single i 1)
  have pr : D.HomogeneousMetricData (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) N (of v)ᵀ :=
    homogeneous_of_dot_eq_zero den'.1 v fun i => ⟨(wed_100 i).1, fun x m => by simpa only [residue_operator_single_one] using (wed_100 i).2 x m⟩
  have separating_coordinates_smul := (red D (F R) (height_growth_bounds_mono_1 s (indicator_transform_le_smul g R))).2.1 _ (arithmeticAction_1 γ y) N (of v)ᵀ pow_100 h_arg_9404 pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (indicator_transform_le_smul g R)).trans (indicator_transform_le_smul g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (separating_coordinates_smul i j).trans (by
    push_cast; gcongr)
  have frobenius_semilinear_generation : U.map (inv_height_bound_iff_mul_mem γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (inv_height_bound_iff_mul_mem γ).mulVecLin | prime_finset_condition_6.valuation_tuple_equivalent (F (F R) * R ^ 2) w} := by
    intro x m
    have is_compatible_lie_extension : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ is_compatible_lie_extension).1 ?_
    have col : ∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (inv_height_bound_iff_mul_mem γ).mulVecLin | prime_finset_condition_6.valuation_tuple_equivalent (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => AckermannBounds_1.exists_int_eq_coordinate (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (local_approximation_bound.eq_zero_of_residue_pairings h_arg_9404 (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1 : complex_coordinate_condition D.n ℤ) by
        simp only [residue_operator_single_one, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : prime_finset_condition_6.EvenHeightInequalities (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have h_loc_3261 : prime_finset_condition_6.InvariantLieSubalgebra (F (F R) * R ^ 2 + R) (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) :=
    frobenius_semilinear_generation.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (h.2 i) le_self_add⟩)
  have h_loc_106 : D.SmallRangeSequence (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) := ⟨h_arg_9404.1, h_arg_9404.2.1, local_approximation_bound.mem_residue_set_map hA.2.2⟩
  have hom : ∀ x, inv_height_bound_iff_mul_mem γ * ad D.L ℚ x = ad D.L ℚ (inv_height_bound_iff_mul_mem γ *ᵥ x) * inv_height_bound_iff_mul_mem γ := (sum_imaginary_smul_eq hγ).2.2.1
  have fixes_ad_kernel : U.map (inv_height_bound_iff_mul_mem γ).mulVecLin ≤ D.exists_common_valuation_denominator (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine mem_matrix_centralizer_iff.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (inv_height_bound_iff_mul_mem γ *ᵥ u) *ᵥ (inv_height_bound_iff_mul_mem γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, norm_bound_operator_action u hu w hw, mulVec_zero]
  have sum_mul_map_sub_sum := ((is_semisimple_ad_of_commuting D _ (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) sl).2.2.2 h_loc_3261).2.2.2.2.1 _ h_loc_106 fixes_ad_kernel
  have Q : ContainsSpecialLinear_1 (F (F R)) := (s.1.trans (indicator_transform_le_smul g R)).trans (indicator_transform_le_smul g _)
  have tendsto_inv_pow_at_top_zero : R ≤ A 0 (F (F R)) := (indicator_transform_le_smul g R).trans (indicator_transform_le_smul g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := exists_uniform_valuation_bound_of_is_algebraic Q tendsto_inv_pow_at_top_zero (algebraic_relation_of_cofinite_specializations Q (by decide))
  have add_le_mul_add_div : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := exists_bounded_conjugate_cocharacter Q (polynomial_sum_range_bound le_rfl) (up r2)
  have mul_pow_add_sq_le : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q add_le_mul_add_div (up tendsto_inv_pow_at_top_zero)
  have polynomial_comparison : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up mul_pow_add_sq_le (by decide : 3 ≤ 9)).trans (g.le _))
  have diff_integral_of_matrix_bounds : F (F (F (F R))) ≤ mem_succ_of_bounded_iteration F R := differential_elimination_bound g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, arithmetic_action_preserves_matrix_condition hγ c, fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (sum_mul_map_sub_sum j.1) (polynomial_comparison.trans diff_integral_of_matrix_bounds)⟩
theorem matrix_condition_of_polynomial_continuity (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) : finite_matrix_growth_condition := fun F g red is_semisimple_ad_of_commuting D R y s sp =>
  ⟨exists_filtered_transform_of_reduction g red is_semisimple_ad_of_commuting polynomial_continuity_condition_holds_1 s sp, fun _ a q q' => height_bound_of_graded_generators g s sp a q q'⟩
theorem finite_matrix_growth_criterion : finite_matrix_growth_condition := matrix_condition_of_polynomial_continuity (polynomial_continuity_of_matrix_extension lie_norm_bound lie_matrix_norm_bound)
end PolynomialMethods.PolynomialGrowth

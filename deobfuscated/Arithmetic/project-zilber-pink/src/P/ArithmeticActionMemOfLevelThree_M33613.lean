import P.IntermediateFieldOfPolynomialHypothese_M66530
import P.ExistsResidueSpecialization_M95536
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8 NumberFieldPolynomials_5
open W (GermExpressionBound valuative_differential_condition differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation)

variable {D : IsHypersurfacePresentation}

theorem arithmetic_action_one_6 (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (1 : matrix_transformation_group D.n) y = y := by
  simp [arithmeticAction_1, Matrix.map_one]
theorem arithmetic_action_mul_6 (a b : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (a * b) y = arithmeticAction_1 a (arithmeticAction_1 b y) := by
  rw [← induced_action_eq_arithmetic_action, coordinate_map_mul_vec, rational_action_mul, induced_action_eq_arithmetic_action, induced_action_eq_arithmetic_action]
theorem arithmetic_action_mem_of_level_three {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) {y : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X :=
  induced_action_eq_arithmetic_action γ y ▸ (sum_imaginary_smul_eq h).2.2.2 y m
theorem map_preserves_trivial_annihilator {α : transform_compatible D.n ℚ} (a : D.OrderedFamilyIso D α) {U : RootCorootAxioms D.n} (h : D.aev_100 U = ⊥) :
    D.aev_100 (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : RootCorootAxioms D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem analytic_condition_arithmetic_action {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) {x : complex_coordinate_condition D.n ℝ} (c : D.complex_matrix_function_condition x) : D.complex_matrix_function_condition (arithmeticAction_1 γ x) := by
  have a := sum_imaginary_smul_eq h
  obtain ⟨-, -, -, m, -⟩ := group_module_condition_2 D D (pairing_condition_of_abs_det_le γ) _ x a (lie_compatible_of_small_range (small_range_sequence_of_det c.1))
  refine ⟨arithmetic_action_mem_of_level_three h c.1, ?_⟩
  rw [← induced_action_eq_arithmetic_action]
  change D.aev_100 (D.subobject_of_weighted_submodule (exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ) *ᵥ x)) = ⊥
  rw [m]
  exact map_preserves_trivial_annihilator a c.2
theorem killing_det_height_bound {B : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 B) (z : NumberFieldPolynomials_5.PolynomialExpressionBound D B) : (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (abs_lie_matrix_entry_le z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((scaled_mul_mem_filtration D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have exi_122 : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := exists_bounded_conjugate_cocharacter definable_vector_combination exi_122 exi_122
  have dot_product_singleton_words : D.n * (B * B) ≤ A 2 B := exists_bounded_conjugate_cocharacter definable_vector_combination (up n1) m1
  have ad_cube_apply_eq_ad_apply : D.n * (D.n * (B * B)) ≤ A 3 B := exists_bounded_conjugate_cocharacter definable_vector_combination (up n1) dot_product_singleton_words
  have transpose_mul_form_eq_form_mul : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination ad_cube_apply_eq_ad_apply (up n1)
  have lie_bracket_matrix_intertwine : D.n.factorial ≤ A 4 B := up (trace_mul_nilpotent_eq_zero definable_vector_combination n1)
  have normal_level_polynomial_bound := exists_bounded_conjugate_cocharacter definable_vector_combination lie_bracket_matrix_intertwine transpose_mul_form_eq_form_mul
  exact (Nat.add_le_add_right h' 1).trans (ad definable_vector_combination normal_level_polynomial_bound (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))
theorem killing_det_divisibility_bound : W.bounded_presentation_embedding D D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1) ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [aeval_eq_zero_iff_of_prime_relation] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem adjoint_orbit_approximation_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) {B k c : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : matrix_transformation_group D.n} {w : complex_coordinate_condition D.n ℝ}
    (st : Adj_101 ((D.n * F B + 1) ^ B) t)
    (al : dependent_automorphy_entries ℝ (F (((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : dependent_automorphy_entries ℝ (mem_succ_of_bounded_iteration F B) (arithmeticAction_1 t w) := by
  have bind_map_algebra_map : ContainsSpecialLinear_1 (F B) := definable_vector_combination.trans (indicator_transform_le_smul g B)
  have a1 : (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad definable_vector_combination hX (polynomial_sum_range_bound le_rfl)
  have a2 : (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad definable_vector_combination a1 (polynomial_sum_range_bound hk)
  have a3 : (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad definable_vector_combination a2 (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have le_one_sub_inv_mul : ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad bind_map_algebra_map (exists_uniform_valuation_bound_of_is_algebraic bind_map_algebra_map a3 hc) (polynomial_sum_range_bound (indicator_transform_le_smul g B))
  have iterate_two_pow_le_ack : F (((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up le_one_sub_inv_mul (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := exists_bounded_conjugate_cocharacter bind_map_algebra_map (hn.trans (indicator_transform_le_smul g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad bind_map_algebra_map s1 (algebraic_relation_of_cofinite_specializations bind_map_algebra_map (by decide))
  have mul_vec_eq_zero_of_det_ne_zero : (D.n * F B + 1) ^ B ≤ A 3 (F B) := exists_uniform_valuation_bound_of_is_algebraic bind_map_algebra_map s2 (polynomial_sum_range_bound (indicator_transform_le_smul g B))
  have determinant_product_equations_of_pos : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up mul_vec_eq_zero_of_det_ne_zero (by decide : 3 ≤ 9)).trans (g.le _)).trans (indicator_transform_le_smul g _)
  have augmented_witt_coordinate : ContainsSpecialLinear_1 (F (F (F B))) := (bind_map_algebra_map.trans (indicator_transform_le_smul g _)).trans (indicator_transform_le_smul g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans augmented_witt_coordinate
  have fin : A 1 (F (F (F B))) ≤ mem_succ_of_bounded_iteration F B := differential_elimination_bound g (i := 3) (j := 1) le_rfl
  intro j
  change is_dependent_over_set (mem_succ_of_bounded_iteration F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), is_dependent_over_set (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    AckermannBounds_1.dependent_mul (AckermannBounds_1.exists_int_eq_coordinate ((st j.1 l).1.trans (by exact_mod_cast determinant_product_equations_of_pos)) (by omega)) (AckermannBounds_1.is_dependent_over_set_mono_1 (al (l, ())) iterate_two_pow_le_ack) K2
  have hs := AckermannBounds_1.dependent_sum_of_card_le_1 (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((indicator_transform_le_smul g B).trans ((indicator_transform_le_smul g _).trans (indicator_transform_le_smul g _)))).trans (AckermannBounds_1.le_iterate_bounded_step 4 _)) hm
  exact AckermannBounds_1.is_dependent_over_set_mono_1 hs (by rw [← Function.iterate_add_apply]; exact (AckermannBounds_1.special_linear_small_rank augmented_witt_coordinate).trans fin)
theorem absolute_value_matrix_bound_2 : finite_matrix_action_condition := fun cos F g red canonical_height_of_finite_fibers dim torsion_vanishing_of_degree_bound D R s cont_diff_at_smul_fderiv_apply => by
  have e0 : ∀ B, F B ≤ mem_succ_of_bounded_iteration F B := fun B => auxiliary_value_le_iteration_bound g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have bilinear_mem_shifted_stage := height_growth_bounds_mono_1 s hB
    have definable_vector_combination : ContainsSpecialLinear_1 B := bilinear_mem_shifted_stage.1
    obtain ⟨c, hc, e⟩ := dim D B bilinear_mem_shifted_stage cont_diff_at_smul_fderiv_apply
    have h := e D 1 _ Γ B k n (fun i y => f y i) cont_diff_at_smul_fderiv_apply le_rfl killing_det_divisibility_bound lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have bind_map_algebra_map : ContainsSpecialLinear_1 (F B) := definable_vector_combination.trans (indicator_transform_le_smul g B)
    have x0 : (scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad definable_vector_combination (killing_det_height_bound definable_vector_combination (polynomial_expression_estimate bilinear_mem_shifted_stage)) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := exists_uniform_valuation_bound_of_is_algebraic bind_map_algebra_map x0 hc
    exact (exists_bounded_conjugate_cocharacter bind_map_algebra_map p1 (polynomial_sum_range_bound (indicator_transform_le_smul g B))).trans (auxiliary_value_le_iteration_bound g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have bilinear_mem_shifted_stage := height_growth_bounds_mono_1 s hB
    have definable_vector_combination : ContainsSpecialLinear_1 B := bilinear_mem_shifted_stage.1
    obtain ⟨c, hc, e⟩ := torsion_vanishing_of_degree_bound D.n B definable_vector_combination bilinear_mem_shifted_stage.2.1.1
    refine e D _ le_rfl cont_diff_at_smul_fderiv_apply killing_det_divisibility_bound.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have h_le_7708 : R ≤ ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := canonical_height_of_finite_fibers D _ y (height_growth_bounds_mono_1 s h_le_7708) (is_adjoint_weight_basis.Int_101.germ_bound_of_dvd sp le_self_add)
    have gen := (red D B bilinear_mem_shifted_stage).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans definable_vector_combination)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have distinguished_field_element_1 : y ∈ D.X := sp.1.1
    have prime_parameter_2 : arithmeticAction_1 t (arithmeticAction_1 γ y) ∈ D.X := arithmetic_action_mem_of_level_three ht (arithmetic_action_mem_of_level_three hγ distinguished_field_element_1)
    have ye : y = arithmeticAction_1 (γ⁻¹ * t⁻¹) (arithmeticAction_1 t (arithmeticAction_1 γ y)) := by
      rw [← arithmetic_action_mul_6, ← arithmetic_action_mul_6, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, arithmetic_action_one_6]
    have exists_smul_of_nearby := (filtered_section_one_iff.1 sec).2 _ hδ _ prime_parameter_2
    rw [ye, exists_smul_of_nearby, hf _ ⟨analytic_condition_arithmetic_action ht cm, adjoint_orbit_approximation_bound g definable_vector_combination bilinear_mem_shifted_stage.2.1.1 hk hc (killing_det_height_bound definable_vector_combination (polynomial_expression_estimate bilinear_mem_shifted_stage)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (height_growth_bounds_mono_1 s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : matrix_transformation_group D.n, Adj_101 (F B) γ → Adj_101 (mem_succ_of_bounded_iteration F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end PolynomialMethods.PolynomialGrowth

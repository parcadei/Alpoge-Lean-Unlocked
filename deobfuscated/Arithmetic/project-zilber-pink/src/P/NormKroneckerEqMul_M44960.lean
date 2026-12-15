import P.ClosedPairOrbitBound_M44880
import P.IntermediatePolynomialCondition_M18914
import P.ExistsBoundedConjugateFields_M18517
import P.IntegralBaseOfPositiveLevel_M95768
import P.PeriodLatticeTransform_M23627
import P.AdMulResidueEqZero_M41786
import P.ExistsMapOfProjectiveRelations_M75138

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 Set
open SiegelGeometry.F (exists_valuation_comparison_family)
variable {D : IsHypersurfacePresentation} {U V W : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}

def theta_hypersurface_compatibility (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).GeneratedFunctionAlgebra k y → D.complex_matrix_function_condition y → ∃ N, D.BoundedCoefficientFamily y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem residue_inf_pp_le_of_valuation_le (h : D.lie_subspace_compatible U y) (h' : D.lie_subspace_compatible V y) (l : V ≤ U) (m : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound V y) : derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 l)) (by rw [finrank_residue_inf_plane h, finrank_residue_inf_plane h']; omega)).ge.trans inf_le_left
theorem le_of_dyadic_valuation_bound (h : D.lie_subspace_compatible U y) (t : D.ultrafilter_bounded V y) (l : V ≤ U) (m : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound V y) : V ≤ transcendental_div_of_algebraic_independent D U V := by
  have p := residue_inf_pp_le_of_valuation_le h t.1 l m
  have i : ∀ v, v ∈ transcendental_div_of_algebraic_independent D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [transcendental_div_of_algebraic_independent, Submodule.mem_iInf]
  refine (t.2 (V ⊓ transcendental_div_of_algebraic_independent D U V) (fun a a1 b evr_100 => ⟨t.1.2.1 a a1.1 b evr_100.1, (i _).2 fun u c => ?_⟩) fun w a =>
    derivation_residue_inf.ge ⟨a.1, mem_real_span_of_rational_duals.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [exists_section_derivative_matrix]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b evr_100.1) (t.1.2.1 a a1.1 _ ((i b).1 evr_100.2 u c))
  · rw [← linear_map_comp_rat_mul_vec, ← ad_rat_cast_2]
    have n := ad_mem_of_mem_derivation_residue h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (cartier_operator_of_perfect_field u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u) *ᵥ y = 0 := by
      rw [ad_mul_vec_eq_neg_swap, mulVec_add, ad_sq_eq_neg h.1 (x := ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := exists_section_derivative_matrix (L := D.L) (cartier_operator_of_perfect_field u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field u) y w
    rw [z, ad_zero_2, zero_mulVec, zero_add] at j
    have k := p ⟨lie_sub_of_sub h.2.1 _ (add_mem (rational_cast_mem_real_span c) n) _ (derivation_residue_set_le_iff.2 l a1), _, j.symm⟩
    rw [Lie.exists_integral_commutator_expansion, ad_add_3, add_mulVec] at k
    exact mem_real_span_of_rational_duals.1 ((add_mem_cancel_right (lie_sub_of_sub t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem le_of_maximal_lie_bound (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (h : D.lie_subspace_compatible U y) (t : D.ultrafilter_bounded V y) (l : V ≤ U) (m : D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound V y) (h' : D.lie_subspace_compatible U x)
    (t' : D.ultrafilter_bounded W x) (l' : W ≤ U) : W ≤ V := by
  have ir := ad_mem_of_rational_generators (L := D.L) (U := U) (V := V) (W := derivation_residue_set V) fun u a v b =>
    rational_cast_mem_real_span ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (le_of_dyadic_valuation_bound h t l m b) u) a)
  have n : D.lie_subspace_compatible V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D U x h').2.2.1
    have := mem_centralizer_iff_ad_mul_vec_eq_zero.1 a2 _ (rational_cast_mem_real_span (l b))
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, ad_sub_1, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (rational_cast_mem_real_span b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (derivation_residue_set_le_iff.2 l')).trans (residue_inf_pp_le_of_valuation_le h' n l ((valuation_bound_le_of_compatible h h'.1).trans (m.trans (valuation_bound_le_of_compatible n h.1)))))
theorem period_domain_image_eq {Γ : Subgroup (matrix_transformation_group D.n)} {γ} (g : γ ∈ Γ) (S : Set (complex_coordinate_condition D.n ℝ)) : mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ '' S) = mem_of_iterate_smul_relation Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (local_approximation_bound.matrix_mul_action_eq_comp_apply _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩)
theorem arithmetic_action_mem_orbit {Γ : Subgroup (matrix_transformation_group D.n)} {γ} (g : γ ∈ Γ) {S : Set (complex_coordinate_condition D.n ℝ)} (h : x ∈ mem_of_iterate_smul_relation Γ S) : arithmeticAction_1 γ x ∈ mem_of_iterate_smul_relation Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [local_approximation_bound.matrix_mul_action_eq_comp_apply, e]⟩
theorem analytic_sequence_action_eq (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (h : D.lie_subspace_compatible U y) (a : x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)) : ∃ V, D.lie_subspace_compatible V x ∧
    mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses V x) = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) ∧ (D.ultrafilter_bounded U y → D.ultrafilter_bounded V x) ∧ ∀ N, D.subalgebra_compatibility U N → D.subalgebra_compatibility V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have weighted_projectors_mul_inverse := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action weighted_projectors_mul_inverse (lie_subspace_compatibility_transfer h b)
  refine ⟨_, c1, by rw [← c2, period_domain_image_eq g, local_approximation_bound.chart_fiber_eq b.2], fun t => ?_, fun N => local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse⟩
  have := (lie_compatible_arithmetic_action D D _ U z ((lv D 3).2 γ weighted_projectors_mul_inverse) (lie_subspace_compatibility_transfer h b)).2.2.2.2 (((lie_normalizer_reduction_1 D U y).2 t).1 z b)
  rwa [local_approximation_bound.action_matrix_mul_vec] at this
theorem analytic_matrix_of_vector_pair {t} (h : D.lie_subspace_compatible U y) (a : D.SmallRangeSequence V y) (l : U ≤ V) (m : D.dyadic_quadratic_valuation_bound V y ≤ D.dyadic_quadratic_valuation_bound U y) (p : ComplexVectorPairData D U t y) : D.complex_matrix_function_condition y := by
  refine (residue_condition_iff_inf_eq_bot h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (descends_to_subfield.mem_iff_centralizes h.1).2 (p.2 _ p.1 (ad_mul_vec_self_1 _))
  have : ad D.L ℝ y *ᵥ w = 0 := ad_mem_of_mem_derivation_residue (W := ⊥) (U := U ⊓ D.subobject_of_weighted_submodule y) (fun z e => p.2 z e.1 (mem_matrix_centralizer_iff.1 c z e.2)) w
    (derivation_residue_inf.ge ⟨residue_inf_pp_le_of_valuation_le (lie_compatible_of_small_range a) h l m ⟨derivation_residue_set_le_iff.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← ad_sq_eq_neg h.1 b.2, this, mulVec_zero]

theorem exists_uniform_generated_translate (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (m0 : integer_exponent_data) (pt : graded_fraction_polynomial_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (matrix_submodule_bound_combined : AdjointGeneratingTriple) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (C : D.LevelIndexedCoordinateFamily) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.GeneratedFunctionAlgebra k y₀ → ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ U, D.ultrafilter_bounded U (arithmeticAction_1 γ y₀) → D.subalgebra_compatibility U X → ∃ y₁ ∈ D.analytic_sequence_of_auxiliary_hypotheses U (arithmeticAction_1 γ y₀), ∃ t k₁,
      ComplexVectorPairData D U t y₁ ∧ C.GeneratedFunctionAlgebra k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A separating_coordinates_smul using fun P => separating_coordinates_smul D P c c0
  choose κ matrix_submodule_bound_combined using fun P P' => matrix_submodule_bound_combined D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := descends_to_subfield.exists_quadratic_killing_pairing_bound D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (integral_base_of_positive_level D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U inu_100 de => ?_⟩
  generalize arithmeticAction_1 γ y₀ = y at *
  obtain ⟨v, wed_100, complex_coordinate_components⟩ := separating_coordinates_smul P U y X hr inu_100.1 de
  obtain ⟨y₁, w, block_perturbation_estimate⟩ := t1 D t U y X v pt inu_100.1 ⟨de.1, complex_coordinate_components⟩
  choose Q differential_coefficient_eval hQ using fun P' => matrix_submodule_bound_combined P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr inu_100 de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (wed_100 p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (integral_base_of_positive_level D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (integral_base_of_positive_level D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, le_one_sub_inv_mul⟩ := t2 D _ σ y u U _ y₁ mk inu_100 w block_perturbation_estimate
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (le_one_sub_inv_mul ▸ tr) r'⟩, _,
      ((m0 D (graded_matrix_ring C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, block_perturbation_estimate, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => differential_coefficient_eval P')).trans (Finset.le_sup 
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem ackermann_iterate_bound {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def theta_hypersurface_compatibility_1 (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) : Prop := ∀ V, SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family ((S.C D).θ 3)) V → {Q | InvolutionPreservingRepresentation D.is_subalgebra_orbit_image V Q}.Finite
theorem matrix_condition_of_normalizer_reduction (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (projection_eq_of_bracket_eq_zero : SiegelGeometry.F.finite_place_chordal_distance_properties) (a0 : multivariate_polynomial_condition_38) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17)
    (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_matrix_data_5 : F.small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (t0 : F.extension_polynomial_atlas_condition) (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (al : alg_of_size_of_invariant_siegel_quot)
    (permuted_coordinate_valuation_gap : theta_locus_cardinality_criterion) (sc : special_locus_height_condition) (wei_121 : G.period_height_and_countable_cover_condition) (ge : G.intermediate_field_polynomial_condition_15) (m0 : integer_exponent_data) (pt : graded_fraction_polynomial_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (matrix_submodule_bound_combined : AdjointGeneratingTriple) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (valuation_of_lie_reduction_1 : finite_prime_condition)
    (polynomial_criterion_of_valuation_reduction : prime_local_pairing_lower_bounds) (S : DerivationEmbeddingInvariance) (complex_of_rooted_direction_system : theta_hypersurface_compatibility S D) : theta_hypersurface_compatibility_1 S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.lie_subspace_compatible U y ∧ W ≤ U ∧ D.ultrafilter_bounded W y ∧ D.dyadic_quadratic_valuation_bound U y ≤ D.dyadic_quadratic_valuation_bound W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, le_one_sub_inv_mul⟩ W' ⟨y, evr_100, blm_100, def_100, par_102⟩ =>
      (le_of_maximal_lie_bound count_le_succ_height_mul_pi evr_100 def_100 blm_100 par_102 a1 a3 a2).antisymm (le_of_maximal_lie_bound count_le_succ_height_mul_pi a1 a3 a2 le_one_sub_inv_mul evr_100 def_100 blm_100)
  choose! X hX using fun (W : RootCorootAxioms D.n) (h : ∃ y, D.lie_subspace_compatible W y) => (count_le_succ_height_mul_pi D W _ h.choose_spec).1
  choose c pd using exists_uniform_generated_translate re separating_coordinates_smul m0 pt t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := descends_to_subfield.exists_bounded_conjugate_fields (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, complex_of_rooted_direction_system⟩ := complex_of_rooted_direction_system
  obtain ⟨c₂, polynomial_criterion_of_valuation_reduction⟩ := polynomial_criterion_of_valuation_reduction D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (permuted_coordinate_valuation_gap D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, h_arg_6169, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.period_function_space_2 D 3 Q := ⟨U₂, y₂, lie_compatible_of_small_range h_arg_6169, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (orbit_image_satisfies_domain_pair_condition n1 (exists_bounded_integer_kernel_generators _ _ _ _ _ B.model).1 (wei_121 D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := closure_nonempty_iff.1 ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 U₂ y₂ h_arg_6169⟩
    obtain ⟨W, n', e', -⟩ := analytic_sequence_action_eq lv lie_normalizer_reduction_1 lie_compatible_arithmetic_action n (l (e₂.ge (local_approximation_bound.subset_group_saturation _ _ map_zeta_ratio_inv_action)))
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := (polynomial_matrix_data_5 D W z).2 n'
    rw [((polynomial_continuity_condition_holds_1 D).2.1 z map_zeta_ratio_inv_action.1).1 determinant_product_equations_of_fintype] at mul_106
    exact q.2 ⟨(s1 _).2 ⟨_, z, shifted_commutator_sandwich_eq_zero, by rw [← e', ((polynomial_continuity_2 D W z n').2.1 _ (lie_compatible_of_small_range shifted_commutator_sandwich_eq_zero) fun w a =>
      ⟨a.1, derivation_residue_set_le_iff.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := (lie_normalizer_reduction_1 D U y).1 n
  have complex_auxiliary_function_1 : Q = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses W y) := analytic_tensor_entry ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, tez_100, twm_100, ((polynomial_continuity_2 D U y n).2.1 W twm_100.1 analytic_tensor_entry.ge).1⟩, rfl⟩
  obtain ⟨d0, k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 v.1).1 (q.1.2 hx), shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  obtain ⟨W', n', e', inu_100, de⟩ := analytic_sequence_action_eq lv lie_normalizer_reduction_1 lie_compatible_arithmetic_action twm_100.1 (arithmetic_action_mem_orbit hγ (complex_auxiliary_function_1.le hx))
  replace inu_100 := inu_100 twm_100
  replace de := de _ (hX W ⟨y, twm_100.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, le_one_sub_inv_mul⟩ := pd W' inu_100 de
  generalize arithmeticAction_1 γ x = x' at *
  rw [← complex_auxiliary_function_1] at e'
  obtain ⟨δ, hδ, exists_subst_hom_preserving_constant⟩ := (coordinate_bound_of_growth D U₂ y₂ (lie_compatible_of_small_range h_arg_6169)).2 3 W' x' n' ((local_approximation_bound.subset_group_saturation _ _).trans (e'.trans e₂).le)
  obtain ⟨evr_100, blm_100, def_100⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (((lv D 3).1 δ).1 hδ).1 (lie_compatible_of_small_range h_arg_6169)
  rw [blm_100] at exists_subst_hom_preserving_constant
  have le := ((lie_normalizer_reduction_1 D W' x').2 inu_100).2.2 _ _ evr_100 exists_subst_hom_preserving_constant
  have h_loc_13784 := fun z (a : z ∈ D.analytic_sequence_of_auxiliary_hypotheses W' x') => ((polynomial_matrix_data_5 D _ _).1 ⟨evr_100.1, evr_100.2.1, local_approximation_bound.mem_residue_set_map h_arg_6169.2.2⟩).1 z (exists_subst_hom_preserving_constant a)
  have m₃ := fun z (a : z ∈ D.analytic_sequence_of_auxiliary_hypotheses W' x') => (((polynomial_continuity_2 D _ _ evr_100).1 z (exists_subst_hom_preserving_constant a)).2.trans def_100).trans (al _ _ (lie_compatible_of_small_range h_arg_6169)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := complex_of_rooted_direction_system y₁ k₁ a3 (analytic_matrix_of_vector_pair (lie_subspace_compatibility_transfer n' a1) (h_loc_13784 _ a1) le (by
    rw [m₃ _ a1, ((polynomial_continuity_2 D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 projection_eq_of_bracket_eq_zero B.model (sc S D) rational_matrix_bound_of_similitude q.1.1
  obtain ⟨β, hβ, p₀, projection_eq_of_bracket_eq_zero, rfl⟩ := e'.ge p1
  have e₀ : D.witt_lift_neighborhood p₀ = Q := ((s2 p₀ projection_eq_of_bracket_eq_zero.1).1.2 ⟨q.1.1, e'.le (local_approximation_bound.subset_group_saturation _ _ projection_eq_of_bracket_eq_zero)⟩).antisymm (p2.ge.trans
    ((s2 _ ((differential_continuity_condition.ControlledDifferentialFactorization.saturation_of_divisor_data.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ projection_eq_of_bracket_eq_zero.1).1.1.1, arithmetic_action_mem_orbit hβ (s2 p₀ projection_eq_of_bracket_eq_zero.1).1.1.2⟩))
  obtain ⟨N, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := polynomial_criterion_of_valuation_reduction W' p₀ y₁ _ N₁ (lie_subspace_compatibility_transfer n' projection_eq_of_bracket_eq_zero) ((((lie_normalizer_reduction_1 D W' x').2 inu_100).1 p₀ projection_eq_of_bracket_eq_zero).2 _ (small_range_sequence_of_det projection_eq_of_bracket_eq_zero.1).2.1
    ((inf_le_inf_right _ (derivation_residue_set_le_iff.2 le)).trans (residue_inf_pp_le_of_valuation_le (lie_compatible_of_small_range (h_loc_13784 _ projection_eq_of_bracket_eq_zero)) (lie_compatible_of_small_range (small_range_sequence_of_det projection_eq_of_bracket_eq_zero.1)) (sInf_le (h_loc_13784 _ projection_eq_of_bracket_eq_zero).2)
      (by rw [m₃ _ projection_eq_of_bracket_eq_zero, ← e₀]; exact (s2 p₀ projection_eq_of_bracket_eq_zero.1).2.1.le)))) ((local_approximation_bound.chart_fiber_eq projection_eq_of_bracket_eq_zero.2).ge a1) de c1
  refine ⟨N, integer_ring_criterion_of_saturation.trans (le_trans (Nat.pow_le_pow_left ?_ _) (ackermann_iterate_bound d0 c₂)),
    e₀ ▸ ((s2 p₀ projection_eq_of_bracket_eq_zero.1).2.2 N).2 (((valuation_of_lie_reduction_1 D).2 p₀ projection_eq_of_bracket_eq_zero.1).2 N curve_point_vanishing_of_fiber_hypotheses).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (le_one_sub_inv_mul.trans
    ((Nat.mul_le_mul scaled_product_le (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (ackermann_iterate_bound d0 c₁))
  omega

open RationalBoxApproximation in
theorem norm_kronecker_eq_mul (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (le_pow_of_exponent_le : SiegelGeometry.F.zilber_pink_height_bound_8) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (lv : F.CanonicalHeights_1) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (reindex_sigma_of_admissible : paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15)
    (fr : RationalBoxApproximation.dehomogenization_coeff_spec_1) (sp : RationalBoxApproximation.valuative_field_condition_2) (exists_unit_intertwiner_2 : lattice_pair_integral_polynomial_condition_1) (S : DerivationEmbeddingInvariance) (h : ∀ D, theta_hypersurface_compatibility_1 S D) : intermediate_polynomial_condition_3 := by
  suffices k : ∀ (D : IsHypersurfacePresentation) Γ, is_arithmetic_subgroup D.L D.y₀ Γ → ∀ V, matrix_domain_condition D.L D.y₀ Γ V → {Q | InvolutionPreservingRepresentation (dyadic_derivation_condition D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, dyadic_derivation_condition D.L D.y₀ Γ T → T ⊆ V → ∃ Q, InvolutionPreservingRepresentation (dyadic_derivation_condition D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨exists_unit_intertwiner_2 n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, exi_119, le, iterate_bound_of_small_index, nm, c, c', n0, n', -, sp, e⟩ := exists_map_of_projective_relations (D := D) n1 exists_bounded_integer_kernel_generators p2 lv symplectic_comparison_of_auxiliary_bounds reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, dyadic_derivation_condition D.L D.y₀ Λ Q → SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := small_range_sequence_spec (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) (mem_of_iterate_smul_relation Λ W)) mul_106).mpr (sp U x shifted_commutator_sandwich_eq_zero)
  have s2 : ∀ Q, dyadic_derivation_condition D.L D.y₀ Γ Q ↔ ∃ T, dyadic_derivation_condition D.L D.y₀ Λ T ∧ Q = SiegelGeometry.F.exists_nsmul_mem_lattice_span (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ T := fun Q => by
    simpa only [subgroup_image_eq_orbit (D := D)] using orbit_image_of_sequence_subset (D := D) le Q
  have power_growth_estimate_of_le_pow := (le_pow_of_exponent_le _ _ (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ D.X (finite_closure_of_mul_sub_mul D Λ) (finite_closure_of_mul_sub_mul D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.definable_of_prime_presentations c'.cl
    (fun T t γ g => differential_continuity_condition.ControlledDifferentialFactorization.matrix_domain_condition_image c'.act c'.definable_of_prime_presentations g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨finite_orbit_of_closed_transfer n1 n' c' s s2 (finite_orbit_of_matrix_domain n1 n' c s
    (fun Q => by simpa only [subgroup_image_eq_orbit (D := D)] using orbit_image_of_sequence_subset (D := D) iterate_bound_of_small_index Q) n0 ?_ (h D)) (e ▸ v.1), fun T => exists_invariant_intermediate_orbit n1 power_growth_estimate_of_le_pow fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := specialization_bounds_eq (D := D) lv (exi_119 γ.2) a
    exact ⟨U', a', e ▸ b.image _, (closure_arithmetic_image nm (exi_119 γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.fg_adjoin_and_is_transcendence_basis (s T t)
end finite_scale_index.analytic_polynomial_data_condition_1

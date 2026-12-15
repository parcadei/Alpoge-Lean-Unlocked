import P.MatrixReductionOfHeightBounds_M90645
import P.ExistsBoundedConjugateFields_M18517
import P.MatrixConditionOfTrace_M03261
import P.CompatibleValuationSmul_M82615

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
theorem integral_transform_estimate_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {D : IsHypersurfacePresentation} (z : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) {t : complex_coordinate_condition D.n ℤ} (l : ∀ i, |t i| ≤ valuation_filtration_piece) : ∃ B ≤ PolynomialMethods.A 9 valuation_filtration_piece, ∀ (v : transform_compatible D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |killing_pairing_ne_zero D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (scaled_mul_mem_filtration D.L ℤ i j))
  have u : ∀ {f : Fin D.n → ℤ} {a : ℕ}, (∀ i, f i ≤ a) → ∑ i, f i ≤ (D.n * a : ℕ) := fun h =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp)
  have := z.1
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have : T ≤ PolynomialMethods.A 1 valuation_filtration_piece := (Int.ofNat_le.1 (hT.ge.trans (u l))).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have : K ≤ PolynomialMethods.A 6 valuation_filtration_piece := (Int.ofNat_le.1 (hK.ge.trans (u fun i => u (PolynomialMethods.PolynomialGrowth.abs_lie_matrix_entry_le z i)))).trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  refine ⟨T ^ 2 * K, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ abs_dot_product_le_1 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(scaled_mul_mem_filtration D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (abs_dot_product_le_1 w _ a)
  refine (abs_dot_product_le_1 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
theorem linear_relations_of_prime_condition (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (m0 : integer_exponent_data) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (integral_base_of_positive_level : multivariate_polynomial_condition_29)
    (valuation_of_lie_reduction_1 : finite_prime_condition) : PolynomialMethods.PolynomialGrowth.arithmetic_analytic_bound_of_matrix_lifting := by
  classical
  intro D PeriodGrowthBounds A definable_vector_combination s pow_100 ⟨t, tb, pt⟩
  have polynomial_criterion_of_valuation_reduction := InvariantSubmodule.finite_linear_relation_bound definable_vector_combination lv polynomial_continuity_2 lie_compatible_arithmetic_action valuation_of_lie_reduction_1 s pow_100
  obtain ⟨c, PP, ⟨c0, re⟩, _, separating_coordinates_smul⟩ := pow_100
  have matrix_submodule_bound_combined := fun P a P' b => InvariantSubmodule.polynomial_expression_comparison definable_vector_combination lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action weighted_monomial_mem s (separating_coordinates_smul P a).1 (separating_coordinates_smul P' b).1 ((separating_coordinates_smul P a).2 P' b) ((separating_coordinates_smul P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := integral_transform_estimate_1 definable_vector_combination s tb
  have : A ≤ A := le_rfl
  have : PolynomialMethods.A 50 A ≤ PolynomialMethods.A 50 A := le_rfl
  have : PP.card + (B * A ^ 2 + 4 + 1) * PolynomialMethods.A 50 A + PolynomialMethods.A 50 A ≤ PolynomialMethods.A 99 A := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  generalize PolynomialMethods.A 50 A = K at *
  intro y₀ k U₀ X hk₀ h_lt_852 h_le_7118 sub_const_mul_ne_zero h_arg_8788
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have weighted_projectors_mul_inverse := (((lv D 3).1 γ).1 hγ).1
  have hk := (integral_base_of_positive_level D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, inu_100⟩ := lie_compatible_arithmetic_action D D _ U₀ y₀ ((lv D 3).2 γ weighted_projectors_mul_inverse) h_lt_852.1
  rw [local_approximation_bound.action_matrix_mul_vec] at cm inu_100
  replace inu_100 := inu_100 h_lt_852
  have de := local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse h_arg_8788
  have le : U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin ≤ D.subobject_of_weighted_submodule (arithmeticAction_1 γ y₀) := (Submodule.map_mono h_le_7118).trans cm.ge
  have exists_valuation_comparison_family : finrank ℚ (D.subobject_of_weighted_submodule (arithmeticAction_1 γ y₀)) ≤ finrank ℚ (D.subobject_of_weighted_submodule y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin ≠ ⊥ := fun e => sub_const_mul_ne_zero (le_bot_iff.1 fun a ha => by
    have z : exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (lift_mul_inv_and_inv_mul γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.BoundedCoefficientFamily (arithmeticAction_1 γ y₀) N → D.BoundedCoefficientFamily y₀ N := fun N h => by
    have := (((valuation_of_lie_reduction_1 D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at this
  generalize U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin = U at inu_100 de le ne
  clear cm
  generalize arithmeticAction_1 γ y₀ = y at hr hk inu_100 le exists_valuation_comparison_family back
  obtain ⟨v, wed_100, complex_coordinate_components⟩ := (separating_coordinates_smul P hP).1 U y X hr inu_100.1 de
  obtain ⟨y₁, w, block_perturbation_estimate⟩ := t1 D t U y X v pt inu_100.1 ⟨de.1, complex_coordinate_components⟩
  choose! Q differential_coefficient_eval hQ using fun P' b => matrix_submodule_bound_combined P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr inu_100 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast wed_100 p q
  obtain ⟨k₁, i₁, d₁⟩ := (integral_base_of_positive_level D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (integral_base_of_positive_level D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, le_one_sub_inv_mul⟩ := t2 D _ σ y u U _ y₁ mk inu_100 w block_perturbation_estimate
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (le_one_sub_inv_mul ▸ tr) r'⟩, _,
      ((m0 D (graded_matrix_ring PeriodGrowthBounds) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    differential_coefficient_eval
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((elliptic_relation_descent le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((valuation_of_lie_reduction_1 D).1 U _ y y₁ inu_100 le ne w block_perturbation_estimate)).trans_le exists_valuation_comparison_family, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := polynomial_criterion_of_valuation_reduction U y y₁ X N₁ inu_100.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
open IntermediateField in
theorem exists_field_containing_coordinate_ratios {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∀ d (x : κ → ℂ), SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ finrank ℚ ℚ⟮ζ⟯ * d := by
  refine fun d x ⟨L, fL, inst_normalized_inverse_data_linear, hL⟩ => ⟨Module.finrank_pos.trans_le inst_normalized_inverse_data_linear, ?_⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ inst_normalized_inverse_data_linear))⟩
theorem polynomial_growth_of_prime_condition (t0 : F.extension_polynomial_atlas_condition) (valuation_of_lie_reduction_1 : finite_prime_condition) : PolynomialMethods.PolynomialGrowth.arithmetic_analytic_bound_of_theta_frame := by
  intro D C c₁ definable_vector_combination nb az pairing_bound_of_geometric_decay ht lt
  replace valuation_of_lie_reduction_1 := (valuation_of_lie_reduction_1 D).2
  have key : ∀ r : ℕ, ∃ b ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (99 * r) c₁, ∀ y k, C.GeneratedFunctionAlgebra k y → finrank ℚ (D.subobject_of_weighted_submodule y) < r →
      ∃ N, D.BoundedCoefficientFamily y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, complex_linear_part_basis⟩ : ∃ a, a = (1 + c₁ + 1 + 1 + 1) * c₁ + (c₁ + (1 + (c₁ + 1 + 1) * c₁ + 1 + 1) * b + 1 + 1 + 1) * c₁ := ⟨_, rfl⟩
      have hb := SiegelGeometry.finite_place_chordal_distance_properties.nat_le_pow_of_real_bound a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, PolynomialMatrix_4.refinement_le_next definable_vector_combination (by
        rw [complex_linear_part_basis]; have := PolynomialMatrix_4.term_le_fibre_bound (99 * r) c₁
        repeat' first | exact .measure_singleton_eq_zero (by with_reducible assumption) | exact .bounded_projection_nat_cast (by decide) | with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul),
        fun y k hk hr => ?_⟩
      clear β
      have e := (valuation_of_lie_reduction_1 y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, inu_100, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := pairing_bound_of_geometric_decay y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk inu_100 nm n0 nd
        obtain ⟨N₁, c1, evr_100⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₁ + 1 + 1) * c₁) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₁ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast evr_100).trans
          (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₁ by exact_mod_cast hN').trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (finrank ℚ (complex_coordinate_condition D.n ℚ) + 1)
  replace β := PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination (β.trans (PolynomialMatrix_4.refinement_le_second_stage (PolynomialMatrix_4.valuation_comparison_of_relations definable_vector_combination (by
    rw [finrank_fin_fun]; exact .mul .exists_exponential_counting_parameters (.add (.measure_singleton_eq_zero nb) .exists_exponential_counting_parameters)))))
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  have fl := exists_field_containing_coordinate_ratios (κ := Fin (C.r 3)) hζ
  have := PolynomialMethods.PolynomialGrowth.adjoin_finrank_le_dependency_degree az
  generalize finrank ℚ (IntermediateField.adjoin ℚ {C.ζ 3}) = e at *
  have u : (e + 2) ^ b ≤ PolynomialMethods.A 9 c₁ := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  intro d y hy hd
  obtain ⟨d0, k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.subobject_of_weighted_submodule y)))
  refine ⟨N, hN.trans (le_trans ?_ (Nat.mul_le_mul u (Nat.pow_le_pow_right d0 (PolynomialMethods.NumberFieldPolynomials_5.up β)))), (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((valuation_of_lie_reduction_1 y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b
theorem matrix_bound_of_polynomial_growth (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (t0 : PolynomialMethods.F.matrix_descent_condition_1) (complex_of_rooted_direction_system : PolynomialMethods.PolynomialGrowth.arithmetic_analytic_bound_of_theta_frame) : PolynomialMethods.explicit_constants_of_matrix_conditions := fun F g ar D C M R s n l => by
  obtain ⟨S, nm, rfl, -⟩ := n.exists_bounded_rational_witness n
  have definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 (F R) := s.1.trans (PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g.toGradedFractionGenerators R)
  have z := fun M l => PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_power_bound_1 (nm.nm D M R s l).ζ (g.pair_eq_code_of_equality R)
  have unit_equation_ratio_height_le := z 3 ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  obtain ⟨a, b, c⟩ := ar D _ M R s n l
  have : F R ≤ F R := le_rfl
  have : PolynomialMethods.A 9 (F R) ≤ PolynomialMethods.A 9 (F R) := le_rfl
  exact PolynomialMethods.F.PolynomialDifferentiation_1.witt_neighborhood_degree_bound f1 t0 _ l.1 l.2.1 (complex_of_rooted_direction_system D _ _ definable_vector_combination (s.2.1.1.trans (PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g.toGradedFractionGenerators R)) unit_equation_ratio_height_le a b c)
    (Nat.mul_le_mul (PolynomialMethods.PolynomialGrowth.adjoin_finrank_le_dependency_degree (z M l)) (PolynomialMethods.PolynomialGrowth.adjoin_finrank_le_dependency_degree unit_equation_ratio_height_le)) (PolynomialMethods.PolynomialGrowth.differential_elimination_bound g.toGradedFractionGenerators (i := 1) (j := 15) (by rw [Function.iterate_one]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination))
theorem analytic_polynomial_growth_6 : PolynomialMethods.PolynomialGrowth.analytic_vanishing_condition := fun lt F S g re pt D R s => by
  have s' := PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s (PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g R)
  intro y k U X a b c d e
  obtain ⟨y₁, k₁, a, b, c, d⟩ := lt D _ _ s'.1 (PolynomialMethods.PolynomialGrowth.polynomial_expression_estimate s') (re D R _ s le_rfl) (pt D R _ s le_rfl) y k U X a b c d e
  have l := PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 1) (j := 99) (R := R) le_rfl
  exact ⟨y₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (PolynomialMethods.PolynomialGrowth.le_pow_of_exponent_le le_rfl l)), c, fun N h => (d N h).imp fun _ h => ⟨h.1, PolynomialMethods.PolynomialGrowth.le_pow_of_exponent_le h.2 l⟩⟩
end finite_scale_index.fib_100.descends_to_subfield

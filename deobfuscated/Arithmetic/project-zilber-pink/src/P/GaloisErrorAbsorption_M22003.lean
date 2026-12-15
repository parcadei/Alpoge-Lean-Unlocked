import P.AffineRelationSystem_M29571
import P.EventuallyAndOfFieldExtensions_M02356
import P.NormSqMulPowLeSumOfSquares_M35809
import P.ExistsExponentialCountingParameters_M18742
import P.ExistsEquivariantCoordinateAlgebra_M00290

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.rational_matrix_bound
open Matrix Complex SiegelGeometry is_admissible_matrix Filter Topology
open MvPolynomial (aeval rename)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le con_101 valuation_comparison_of_relations le_expansion up exp_iterate_add)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 ht field_height_constant DifferentialHeightData InvolutionPreservingRepresentation tendsto_padic_of_pow_dvd_sub deriv_div_sub_of_eigenvectors valuation_bound_mapped_linear_sum definable_coordinate_bounds Gal_100 integral_differential_tensor_lattice)
open is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open differentiable_function_integral_estimate.H (rational_coefficient_bound block_mem_lie_algebra_iff continuous_measure_condition_4 bounded_data_for_prescribed_zero_set number_field_product_bound bounded_integer_data_of_bijective_pairing integer_exponents_for_polynomial_family height_le_mul_field_constant_add_finrank integral_form_condition)
variable {g r M : ℕ}

theorem subset_closed_under_linear_combination {𝔲 : is_admissible_matrix.Sub r} {ι : Type} (s : Finset ι) {χ : analytic_index_space r → ℤ} {e : ι → analytic_index_space r → ℤ} (n : ℤ) (a : ι → ℤ) (h : subset_polynomial 𝔲 χ)
    (he : ∀ i, subset_polynomial 𝔲 (e i)) : subset_polynomial 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem aeval_eq_zero_iff_of_clear_denominators {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem galois_error_absorption {R μ n : ℕ} (h_loc_15100 : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : WittCoordinateLift (g + r)) :
    2 * Fintype.card (ConjugatePeriodLattice M T × (is_admissible_complex_matrix g r M ⊕ InvolutionPreservingRepresentation r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ differential_function_condition g r M (InvolutionPreservingRepresentation r ⊕ Fin n)) ≤ E 11 R ∧
    exists_ring_maps_with_nilpotent_images 5 R ≤ E 11 R ∧ 2 * exists_ring_maps_with_nilpotent_images 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × FiniteRelationWitnesses g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (exists_ring_maps_with_nilpotent_images 5 R) := fun _ => le_rfl
  have b : Le 2 R (exists_ring_maps_with_nilpotent_images 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [exp_iterate_add]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨con_101 (k := 10) h_loc_15100 ?_, up (valuation_comparison_of_relations h_loc_15100 a.mono), up (valuation_comparison_of_relations h_loc_15100 (Le.mul Le.exists_exponential_counting_parameters b).mono), up le_rfl,
    up (con_101 (k := 20) h_loc_15100 ?_)⟩ <;>
  repeat' first | (apply Le.relation_term_value; with_reducible assumption) | (apply Le.measure_singleton_eq_zero; with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.le_card_fin | apply Le.le_card_sum | apply Le.le_card_prod | apply Le.le_card_option | apply Le.le_card_subtype | apply Le.le_card_fun)

attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images in
theorem top (h0 : integral_differential_tensor_lattice) (combine_algebra_blocks : admissible_weight) (go : arithmetic_level_condition 7) (iterated_ideal_bounds_of_projective : continuous_measure_condition_4) (exists_glued_residue_data : bounded_data_for_prescribed_zero_set) (exists_uniform_evaluation_bound : number_field_product_bound) (exists_bounded_eliminant_of_invariant_family : bounded_integer_data_of_bijective_pairing) (par : integer_exponents_for_polynomial_family) (arithmetic_polynomial_of_analytic_data : height_le_mul_field_constant_add_finrank)
    (inv : integral_form_condition) (tan : indexed_period_witness_of_nonvanishing) : polynomial_filtration_condition_2 := by
  classical
  rintro core g M lv r 𝔲 D R exists_common_period_mod_ideal μ hμ 𝒢 pr k k₁ _ _ a T valuation_extension_of_weighted_sequences y t rational_box_approximation_of_definable_1 rk homogeneous_system_of_integral_extension ⟨s, c, evr_100, blm_100, def_100⟩ nonarchimedean_sum_le_one_mul wt
  have hT : T ∈ theta_coordinate_value_pow_four_transform g r := homogeneous_system_of_integral_extension.1
  have conjugate_orbit_condition : M ≤ R := (le_expansion 95 M).trans exists_common_period_mod_ideal.1.1
  have h_loc_15100 : ContainsSpecialLinear_1 R := lv.indexed_integral_expression.mono conjugate_orbit_condition
  have directional_data_of_sequence : g ≤ R := (Nat.le_add_right g r).trans exists_common_period_mod_ideal.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans exists_common_period_mod_ideal.1.2
  have h4 : 4 ∣ M := lv.dvd_of_eval_norm_le (by norm_num) (le_trans (by norm_num) ((Ari_100.exi_138 g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : ConjugatePeriodLattice M T, ∀ m ∈ s, is_admissible_matrix.co M T (some m, c₀.1 (some m)) = is_admissible_matrix.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((combine_algebra_blocks g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if is_admissible_matrix.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg blm_100, if_neg ((def_100 m hm).trans_ne blm_100), def_100 m hm]
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := galois_error_absorption h_loc_15100 directional_data_of_sequence rR conjugate_orbit_condition hμ exists_common_period_mod_ideal.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, paired_splitting_comparison⟩ := exists_bounded_eliminant_of_invariant_family r R 𝔲 s h_loc_15100 rR exists_common_period_mod_ideal.2.2.2 evr_100
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R h_loc_15100 exists_common_period_mod_ideal μ 𝒢 c₀.1 pr
  have pp : ∀ χ, subset_polynomial 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have integrable_fderiv_smul := fun c => weighted_power_field_descent (fun e => inv g M lv r 𝔲 D R exists_common_period_mod_ideal T hT k e rational_box_approximation_of_definable_1 rk) c pp
  have cn := coeff_none_eq_eval (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : ConjugatePeriodLattice M T × (is_admissible_complex_matrix g r M ⊕ InvolutionPreservingRepresentation r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = adjoin_image_eq_top_of_base_change c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, integrable_fderiv_smul j.1.1 j.2⟩, fun _ _ => rfl⟩
  have graded_coordinate_value : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = tangent_minor_cross_identity M (c₀.1 none) (local_component_lifting T) b := fun b => by
    rw [hx, adjoin_image_eq_top_of_base_change, Sum.elim_inl, cn, cn, tangent_minor_cross_identity]
  have gt : ∀ (c : ConjugatePeriodLattice M T) o b, (x (c, .inl (o, b)) : ℂ) = tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) b (nonpos_of_binary_coordinates T o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) (c.1 o) (nonpos_of_binary_coordinates T o) :=
    fun c o b => (hx c _).trans (show is_admissible_matrix.co M T (o, b) / is_admissible_matrix.co M T (o, c.1 o) = _ by
      rw [coefficient_eq_mul_exp hT.1 o b, coefficient_eq_mul_exp hT.1 o (c.1 o), mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : ConjugatePeriodLattice M T) o, coordinate_subspace_1 v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, deriv_div_sub_of_eigenvectors M (local_component_lifting T) (c₀.1 none) 0 w b = ∑ a, A b a * deriv_div_sub_of_eigenvectors M (local_component_lifting T) (c.1 o) (nonpos_of_binary_coordinates T o) w a :=
    fun v E' c o a1 a2 a3 le_one_sub_inv_mul => (exists_uniform_evaluation_bound g M R h4 lv.1 h_loc_15100 directional_data_of_sequence conjugate_orbit_condition _ hT.2 k (c₀.1 none) (c.1 o) (nonpos_of_binary_coordinates T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' rational_box_approximation_of_definable_1 (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (coefficient_eq_mul_exp (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨graded_coordinate_value b, gt c o b, le_one_sub_inv_mul _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, tendsto_diagonal_of_uniform⟩ := exists_glued_residue_data g M R h4 lv.1 h_loc_15100 directional_data_of_sequence conjugate_orbit_condition {c | number_field_evaluation_estimate M (local_component_lifting T) c = 0} (c₀.1 none)
  have ok : BoundedCoefficientFamily.AffineRelationSystem ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, rational_box_approximation_of_definable_1⟩, fun b => x (c₀, .inl (none, b)), x, A, Gal_100 M 𝔲 T⟩ (E 11 R) := by
    refine ⟨h_loc_15100.E 11, f1, hT, rfl, graded_coordinate_value, hx, tendsto_diagonal_of_uniform _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(iterated_ideal_bounds_of_projective _ _ _ _ 0).1 (sq c).1 f2, fun a b => (iterated_ideal_bounds_of_projective _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (paired_splitting_comparison _
        (subset_closed_under_linear_combination sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ => tan g M lv r R exists_common_period_mod_ideal.1 T hT c₀.1 c₀.2 w ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, fun f h => four_tuple_coordinates f (h.mono lie_bracket_matrix_intertwine)⟩, om,
      fun v c χ O hb hV h => abs_val_eq_one_of_valuation_eq_one v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z int_109 => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 le_one_sub_inv_mul => par _ T valuation_extension_of_weighted_sequences c₀.2 Δ S a1 a2 a3 nonarchimedean_sum_le_one_mul ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (le_expansion 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z int_109
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, adjoin_image_eq_top_of_base_change, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := prod_div_zpow_of_sum_zero (fun o => is_admissible_matrix.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, projection_eq_of_bracket_eq_zero⟩
      have e : ∀ T' : WittCoordinateLift (g + r), aeval (Sum.elim (block_mem_lie_algebra_iff a) (adjoin_image_eq_top_of_base_change c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (adjoin_image_eq_top_of_base_change c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← aeval_eq_zero_iff_of_clear_denominators p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (le_one_sub_inv_mul _ ((zero_free_polydisc_rename p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two map_ring_bifiltration_exp_mul_exp)) ((e T).2 projection_eq_of_bracket_eq_zero)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := height_constant_parameter_rank_nonneg k wt
  have e2 := (coordinate_field_lift (c₀ := c₀.1) h0 homogeneous_system_of_integral_extension.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have spe_100 : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [height_eq_of_complex_coordinates_eq x, Fintype.sum_prod_type, height_eq_of_complex_coordinates_eq]
    exact Finset.single_le_sum (f := fun c => ∑ j, padic_series_coeff (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => padic_series_coeff_nonneg _)
      (Finset.mem_univ c₀)
  have exists_injective_matrix_extension : ∀ b, padic_series_coeff (x (c₀, .inl (none, b))) ≤ E 20 R * (field_height_constant k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : FiniteRelationWitnesses g M × FiniteRelationWitnesses g M → k, ∀ c, (u c : ℂ) = definable_coordinate_bounds (number_field_evaluation_estimate M (local_component_lifting T)) c :=
      ⟨fun c => ⟨_, by
        have := integrable_fderiv_smul (fun _ => c.2) (.inl (none, c.1))
        rwa [adjoin_image_eq_top_of_base_change, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((graded_coordinate_value b).trans (hu (b, c₀.1 none)).symm)]
    exact (coefficient_le_height u _).trans (arithmetic_polynomial_of_analytic_data g M lv R ⟨exists_common_period_mod_ideal.1.1, directional_data_of_sequence⟩ _ hT.2 k u rational_box_approximation_of_definable_1 hu)
  have s0 := (padic_series_coeff_nonneg _).trans (exists_injective_matrix_extension (c₀.1 none))
  have z0 : padic_series_coeff (0 : k) = 0 := by rw [padic_series_coeff, Height.logHeight₁_zero, zero_div]
  have map_zeta_ratio_inv_action : padic_series_coeff (⟨_, rational_box_approximation_of_definable_1⟩ : k) = 0 := by
    have := (differentiable_function_integral_estimate.P.coordinate_derivative_of_simple_root h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (differentiable_function_integral_estimate.P.block_entry_formulas h0 k ⟨_, rational_box_approximation_of_definable_1⟩).symm.trans this
  have finite_prime_condition_of_max_valuation_diff := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => augmented_inverse_family_property (ζ := (⟨_, rational_box_approximation_of_definable_1⟩ : k)) (p := 0) (q := 0)
    (fun w => padic_series_coeff w ≤ E 20 R * (field_height_constant k + Module.finrank ℚ k)) (map_zeta_ratio_inv_action.trans_le s0)
    (fun b => ⟨exists_injective_matrix_extension b, by rw [padic_series_coeff, Height.logHeight₁_inv]; exact exists_injective_matrix_extension b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [height_eq_of_complex_coordinates_eq (BoundedCoefficientFamily.extended_coordinate_values _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (height_eq_of_complex_coordinates_eq a).ge finite_prime_condition_of_max_valuation_diff) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => padic_series_coeff_nonneg (a i)).trans (height_eq_of_complex_coordinates_eq a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 bracket_eq_zero_of_fixed) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (spe_100.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × FiniteRelationWitnesses g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end differentiable_function_integral_estimate.rational_matrix_bound

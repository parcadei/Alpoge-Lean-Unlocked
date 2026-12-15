import P.WeightedIrreducibilityBounds_M10298
import P.FinrankAdjoinLeCardOfGaloisLabels_M29489
set_option autoImplicit false

open CanonicalHeights_1 CanonicalHeights_1.P.NaturalEstimates Matrix in
theorem CanonicalHeights_1.P.canonical_height_reduction (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (mod : CanonicalHeights_1.uniform_valuative_condition) (height_estimate_of_valuation_family : CanonicalHeights_1.height_bound_by_coordinate_with_error) (canonical_height_bound_1 : CanonicalHeights_1.norm_kernel_descent_scaling) (group_bound_of_absolute_bound : CanonicalHeights_1.dot_product_vanishing_on_add_subgroup_closure) (reduction_to_complete_local_rings : CanonicalHeights_1.number_field_prime_condition_58) (ker : CanonicalHeights_1.field_integral_degree_bound_condition) (canonical_height_criterion : CanonicalHeights_1.weighted_irreducibility_automorphism_condition) (scaled_matrix_intertwining : CanonicalHeights_1.homogeneous_matrix_data_for_doubling)
    (common_zero_arithmetic_estimate : CanonicalHeights_1.one_le_pow_mul_of_weighted_irreducibility_1) (height_matrix_bound_of_local_estimates : CanonicalHeights_1.exists_linear_equiv_with_height_bound) : CanonicalHeights_1.graded_vanishing_filtration_bound_2 := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 group_action_of_lie_data hS exi_145 iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := height_estimate_of_valuation_family ι T D k R β x ξ τ M L G₀ E
  obtain ⟨bracket_quadratic_form_le, -, eva_104⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace canonical_height_bound_1 := canonical_height_bound_1 ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace canonical_height_criterion := canonical_height_criterion ι T D k R β x ξ τ M
  replace scaled_matrix_intertwining := scaled_matrix_intertwining ι T D k R β x ξ τ M
  replace common_zero_arithmetic_estimate := common_zero_arithmetic_estimate ι T D k R β x ξ τ M
  replace height_matrix_bound_of_local_estimates := fun g (k₁ : LevelFieldConditions) (_ : NumberField k₁) F => height_matrix_bound_of_local_estimates ι T D k R β x ξ τ M g k₁ F (exists_ring_maps_with_nilpotent_images 9 R)
  beta_reduce at canonical_height_bound_1 ker canonical_height_criterion scaled_matrix_intertwining common_zero_arithmetic_estimate height_matrix_bound_of_local_estimates hq hL
  have m := fun j j' h => canonical_height_bound.1 j j' R R h le_rfl
  have c0 := canonical_height_bound.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have integer_ring_criterion_of_saturation := m 4 6 (by omega)
  have curve_point_bound_of_auxiliary_bounds := m 6 9 (by omega)
  have valuation_extension_of_approximation := (NaturalEstimates.exists_ring_model_of_product_independence (show 10 ≤ exists_ring_maps_with_nilpotent_images 3 R by omega)).trans ((canonical_height_bound.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have polynomial_reduction_of_finite_count := canonical_height_bound.2.1 6 R
  have g1 := lt_ack_right 7 (exists_ring_maps_with_nilpotent_images 9 R)
  have g2 : _ ≤ ack 8 R := (canonical_height_bound.2.2.1 8 _ _ (le_self_add.trans (canonical_height_bound.2.1 8 (ack 7 (exists_ring_maps_with_nilpotent_images 9 R))))).trans (canonical_height_bound.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (exists_ring_maps_with_nilpotent_images 9 R) = G at height_matrix_bound_of_local_estimates g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize exists_ring_maps_with_nilpotent_images 9 R = κ at height_matrix_bound_of_local_estimates curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation g1
  generalize exists_ring_maps_with_nilpotent_images 6 R = e₆ at ker integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds polynomial_reduction_of_finite_count
  generalize exists_ring_maps_with_nilpotent_images 4 R = e₄ at common_zero_arithmetic_estimate integer_ring_criterion_of_saturation
  generalize exists_ring_maps_with_nilpotent_images 3 R = c at canonical_height_bound_1 hq c0 c1 c2 valuation_extension_of_approximation
  generalize exists_ring_maps_with_nilpotent_images 2 R = w₂ at scaled_matrix_intertwining c2
  generalize exists_ring_maps_with_nilpotent_images 1 R = w₁ at canonical_height_criterion hL c1
  clear m canonical_height_bound
  replace c0 : R + 16 ≤ c := by omega
  replace polynomial_reduction_of_finite_count : 1 ≤ e₆ := by omega
  have polynomial_criterion_of_valuation_bounds : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have level_subgroup : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have period_function_space : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ bounded_degree_locus e x {a | a ∈ AddSubgroup.closure S ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ CanonicalHeights_1.exists_ring_model_of_product_independence (compare_compatible_matrix_images e y) (compare_compatible_matrix_images 0 y) = p ⬝ᵥ compare_compatible_matrix_images e y := fun y => by
      simp [dotProduct, CanonicalHeights_1.exists_ring_model_of_product_independence, compare_compatible_matrix_images, Fintype.sum_prod_type]
    refine exi_145 b e p fun a s => (u _).symm.trans (group_bound_of_absolute_bound ι ι T x x _ _ e 0 _ S E.mem_of_coordinate_extension E.mem_of_coordinate_extension (fun w r => (u _).trans (hp w ⟨?_,
      (eva_104 S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (sq_box_card_le_pow (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_polynomial_gl_curve_of_nilpotent (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have int_109 : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le int_109
  generalize (G : ℝ) ^ (2 * G) = N at wd exists_symplectic_action_with_shift int_109
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : LevelFieldConditions) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → LocalAutomorphismCompatibility k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      GradedVanishingFiltration ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, GeneratedFunctionAlgebra k₁ (F i)) ∧ ∀ a, HomogeneousEliminationData (F *ᵥ compare_compatible_matrix_images 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (scaled_matrix_intertwining g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (bracket_quadratic_form_le n a)).trans_le (exists_rescaled_parameter_bounds hn (by positivity) ha.2))).imp_left
      fun j n a => ((canonical_height_bound_1 _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have submodule_estimate_of_analytic_bounds : ∀ y : ι → Q, LocalAutomorphismCompatibility ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, GradedVanishingFiltration ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, relation_coefficients, h_loc_5738⟩ : ∃ V, GradedVanishingFiltration ξ V ∧ ∀ H, GradedVanishingFiltration ξ H → V ≤ H := ⟨sInf {H | GradedVanishingFiltration ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨submodule_estimate_of_analytic_bounds _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have vanish_of_mul_vec_eq_zero := n0 V relation_coefficients
  have tez_100 : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := common_quadratic_bound C1 tez_100 vanish_of_mul_vec_eq_zero (hL V relation_coefficients)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  have cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds k x S t U := ⟨t0, mem_subfield_of_algebraic_sequence, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have rational_matrix_subspace_power_bounds : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ period_function_space.ne'⟩
    obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := exi_138 (κ := κ) C1 (by exact_mod_cast valuation_extension_of_approximation) level_subgroup exists_symplectic_action_with_shift (Nat.one_le_cast.2 d1) t0 int_109 hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ rational_matrix_subspace_power_bounds (by omega)) (by linarith)).trans h.le)
    have h_le_1061 : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, exists_extension_matrix_data, transfer_of_algebraic_independent_images, fx, derivative_transformed_section⟩ := reduction_to_complete_local_rings k (U / Z) M.fd h_le_1061
    obtain ⟨g, a1, -, a2⟩ := canonical_height_criterion S t U cont_diff_at_smul_fderiv_apply exi_145
    have exists_invariant_of_bounded_degree := a2 k₁ fun z hz f => fx z hz fun s exists_rational_intertwiner_of_weight_vanishing => f s (iso s (ker s Z S t U group_action_of_lie_data (by omega) cont_diff_at_smul_fderiv_apply (h.le.trans triple_sub_one_mul_eq_zero) exists_rational_intertwiner_of_weight_vanishing))
    have hb : ∀ a, exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((cont_diff_at_smul_fderiv_apply.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right tez_100 (by linarith)))).trans par_102
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg vanish_of_mul_vec_eq_zero) fun a ha l => ⟨exists_invariant_of_bounded_degree a ha, hb a (l.trans def_100)⟩).2
    obtain ⟨g', hg⟩ := height_matrix_bound_of_local_estimates g k₁ exists_extension_matrix_data F ω (by omega) f1 f2 (finrank_adjoin_le_card_of_galois_labels (IntermediateField.finrank_le_of_le_right transfer_of_algebraic_independent_images) hd h_le_1061 derivative_transformed_section evr_100)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨exists_invariant_of_bounded_degree a ha.1, (mul_le_mul_of_nonneg_left ha.2 period_function_space.le).trans blm_100⟩) hb
    exact auxiliary_height_bound.not_ge (h_loc_5738 _ (eq g' ⊤ _ (div_nonneg vanish_of_mul_vec_eq_zero κ.cast_nonneg) fun a ha l => ⟨submodule_estimate_of_analytic_bounds _, hg a (exists_invariant_of_bounded_degree a ha) (l.trans def_100)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast determinant_product_equations_of_fintype) (Nat.cast_le.2 (by omega)) (by omega) integer_ring_criterion_of_saturation t0 key fun l =>
    (common_zero_arithmetic_estimate (Z ^ (e₆ + 1)) S t U cont_diff_at_smul_fderiv_apply (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) exi_145).trans_eq (by rw [Nat.cast_pow])
  have four_tuple_coordinates : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast unit_equation_ratio_height_le) t0
  exact ⟨f1.trans four_tuple_coordinates, fun n a => (relation_coefficients n a).trans (f2.trans four_tuple_coordinates)⟩

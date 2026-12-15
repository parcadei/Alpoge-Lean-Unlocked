import P.QuadraticValuationBound_M91117

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valued_derivation_estimate_1 [IsAlgClosed K] [CharZero K] (hA : field_valuation_bound_1) (hL : Loc) {v : Fin 4 → F} (s : Com_101 D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : WeightedFiberEstimate 2 w δ) (fr : QuadraticValuationEstimates w δ q) (tendsto_inv_pow_at_top_zero : valued_derivation_condition_1 D w δ q v 0)
    (r1 : valued_derivation_condition_1 D w δ q v 1) (o : algebraic_valuation_subring w v) :
    (w (bounded_aeval_of_common_denominator D v 0 1 3) * w (bounded_aeval_of_common_denominator D v 1 3 3)) ^ 7 = arithmetic_compatibility_of_three_comparisons D w δ v ∧ w (bounded_aeval_of_common_denominator D v 0 3 3) = w (bounded_aeval_of_common_denominator D v 1 3 3) := by
  have auxiliary_polynomial_substitution_1 := hL.2.1 K F D v s w δ q h2 ap fr
  have polynomial_bound_by_sixth_power := (o.exists_adjoin_coeffs_of_valuation_cover s).2
  have a := hA hL K F D v s w δ q h2 ap fr (polynomial_bound_by_sixth_power ▸ o.1) (polynomial_bound_by_sixth_power ▸ o.2) tendsto_inv_pow_at_top_zero
  have b := hA hL K F D _ (s.exists_perm_iff_constant_on_classes (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [valuation_quadruple_perm, ← polynomial_bound_by_sixth_power]; exact o.2)
    (by rw [valuation_quadruple_perm, ← polynomial_bound_by_sixth_power]; exact o.1) ((valued_derivation_permutation_iff _ (auxiliary_polynomial_substitution_1.2.1 _) 0).2 r1)
  rw [pp_comp_perm_1, pp_comp_perm_1, auxiliary_polynomial_substitution_1.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [pair_value_symmetric w s.ne 1 0] at b
  simp only [valuation_approximation_eq polynomial_bound_by_sixth_power] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => auxiliary_polynomial_substitution_1.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem polynomial_criterion_of_field_criterion (hD : valued_derivation_condition) : global_polynomial_estimate := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m strict_valuation_product_bounds
  have sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FinitelyIndexedField (C.S x) t := fun x => have ⟨t, h, _⟩ := C.empty_set_condition x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection h.1
  choose q0 hq using hq
  have sum_mul_map_sub_sum := s.exists_perm_iff_constant_on_classes σ
  have auxiliary_polynomial_substitution_1 := fun x d => hL.2.1 K F D u s _ _ _ ((directional_valuation_two_lt_one (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have real_imag_entry_realizations := fun x d k => directional_quadratic_estimate_2 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection (hq x)
  have first_variable_not_mem_ideal : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have h_loc_13500 : sum_109 X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).wei_121 _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).sum_compl_eq_zero_1]
  have residue_coordinate_1 : ∀ x d, arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => eq_of_coordinates_eq (auxiliary_polynomial_substitution_1 x d).1 first_variable_not_mem_ideal
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans h_loc_13500.symm)
  have pow_100 := fun x d k => (valued_derivation_permutation_iff σ ((auxiliary_polynomial_substitution_1 x d).2.1 σ) k).2 ((real_imag_entry_realizations x d k).2.2 trivial)
  have LevelFieldConditions := fun x d o => valued_derivation_estimate_1 (valuation_condition_imp_extension hD) hL sum_mul_map_sub_sum ((directional_valuation_two_lt_one (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (pow_100 x d 0)
    (pow_100 x d 1) o
  have h_loc_8901 := fun x => hL.2.1 K F D _ sum_mul_map_sub_sum _ _ _ (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection (hq x)
  have six_row_relation_term : ∀ x, arithmetic_compatibility_of_three_comparisons D (C.S x).wei_121 (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have exists_orbit_parameters : ∀ x d, arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((auxiliary_polynomial_substitution_1 x d).2.1 σ).trans (residue_coordinate_1 x d)
  simp only [exists_orbit_parameters] at LevelFieldConditions
  have conjugate_matrix_action_bound := fun d => directional_strict_comparison_1 s.ne (C.S x0) d σ strict_valuation_product_bounds
  replace conjugate_matrix_action_bound := fun d => (conjugate_matrix_action_bound d).trans_eq (valuation_invariant_perm _ u σ).symm
  replace strict_valuation_product_bounds := strict_valuation_product_bounds.trans_eq (valuation_invariant_perm _ u σ).symm
  have h_loc_4751 := fun e => exists_adjacent_direction s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have map_tensor_action_1 := fun δ => mem_generated_set_of_mem_list one_pos (pair_sum_mem_relations (D := D) δ u (σ 0) (σ 1))
  have valuation_eq_uniformizer_pow_2 := fun w => valuation_quadruple_perm w u σ
  have sum_range_double_even_odd := valuation_locus_of_subset s.ne f hB C sub
  have mu := fun δ a => mem_generated_set_of_mem_list one_pos (coordinate_mem_relation_space D δ u (σ a))
  have local_congruence_of_intertwining := fun δ a b => mem_generated_set_of_mem_list one_pos (log_deriv_ratio_mem_relations_1 (D := D) δ u (σ a) (σ b))
  have mul_idempotent_both := fun δ a b c => denominator_mem_bounded_indices (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => not_translated_of_uniform_max s.ne (C.S x0) (i := σ i)
  have transform_polynomial_pair := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨def_101, ist_100⟩ := sum_mul_map_sub_sum.sum_mul_log_deriv_ratio_eq_zero
  have v0 := sum_mul_map_sub_sum.ne 0; have v1 := sum_mul_map_sub_sum.ne 1; have v2 := sum_mul_map_sub_sum.ne 2; have v3 := sum_mul_map_sub_sum.ne 3
  have h_ne_zero_720 := sum_mul_map_sub_sum.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).wei_121 a = (C.S x).wei_121 b := fun x d _ _ h =>
    le_antisymm (DirectionalValuationData.weight_gap_mono _ d h.le) (DirectionalValuationData.weight_gap_mono _ d h.ge)
  have units : ∀ x d, algebraic_valuation_subring ((C.S x).w d) v → ¬ algebraic_valuation_subring (C.S x).wei_121 v → (C.S x).wei_121 (v 0) = (C.S x).wei_121 (v 1) →
      ∀ i, (C.S x).wei_121 (v i) = n746359 (C.S x).wei_121 v := fun x d o n e i => by
    have analytic_tensor_entry : (C.S x).wei_121 (v 3) = n746359 (C.S x).wei_121 v := valuation_max_four_eq.2 fun j => DirectionalValuationData.weight_gap_mono _ d (valuation_max_four_eq.1 (o.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).2 j)
    have tez_100 : (C.S x).wei_121 (v 1) = (C.S x).wei_121 (v 3) := le_antisymm (valuation_max_four_eq.1 analytic_tensor_entry 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (tez_100.trans analytic_tensor_entry), tez_100.trans analytic_tensor_entry, (back x d (o.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).1).trans analytic_tensor_entry, analytic_tensor_entry]
  have exists_analytic_extension_3 : ¬ algebraic_valuation_subring (C.S x0).wei_121 v := fun o => nm 3 (fun d =>
    (algebraic_valuation_subring.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum ⟨DirectionalValuationData.dir_102 _ d o.1, DirectionalValuationData.dir_102 _ d o.2⟩).2.trans (valuation_eq_uniformizer_pow_2 _)) m
  obtain ⟨d0, sum_compl_eq_zero_1⟩ : ∃ d, algebraic_valuation_subring ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((four_max_cases sum_mul_map_sub_sum (hD K F D _ sum_mul_map_sub_sum _ (conjugate_matrix_action_bound d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (valuation_eq_uniformizer_pow_2 _)) m
  obtain ⟨h_le_6287, tendsto_inv_pow_at_top_zero⟩ := hD K F D _ sum_mul_map_sub_sum _ strict_valuation_product_bounds
  have pu := (four_max_cases sum_mul_map_sub_sum h_le_6287).resolve_right fun p => exists_analytic_extension_3 ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 sum_compl_eq_zero_1 exists_analytic_extension_3 (pu.1.trans pu.2.symm)
  have ne : bounded_aeval_of_common_denominator D v 0 1 3 ≠ 0 ∧ bounded_aeval_of_common_denominator D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact first_variable_not_mem_ideal (by rw [← (LevelFieldConditions x0 d0 sum_compl_eq_zero_1).1, z]; simp)
  have h_ne_zero_399 : exists_integral_adjoint_separator D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [bounded_aeval_of_common_denominator, z])
  have h_ne_zero_1115 : exists_integral_adjoint_separator D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [bounded_aeval_of_common_denominator, z])
  have inv_product_pos_and_le_inv_mul_pow : ∀ x d, algebraic_valuation_subring ((C.S x).w d) v → (C.S x).w d (exists_integral_adjoint_separator D (v 0 / v 1)) < (C.S x).w d (exists_integral_adjoint_separator D (v 0 / v 3)) →
      (C.S x).w d (exists_integral_adjoint_separator D (v 1 / v 3)) = (C.S x).w d (exists_integral_adjoint_separator D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (exists_integral_adjoint_separator D (v 1 / v 3)) = (C.S x).w d (exists_integral_adjoint_separator D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← def_101])
      have b := (LevelFieldConditions x d o).2
      simp only [bounded_aeval_of_common_denominator, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, h_ne_zero_1115]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, algebraic_valuation_subring ((C.S x).w d) v → (C.S x).wei_121 (bounded_aeval_of_common_denominator D v 0 1 3 * bounded_aeval_of_common_denominator D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact eq_of_coordinates_eq (by simp [ne]) first_variable_not_mem_ideal (by rw [← (LevelFieldConditions x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [h_loc_13500, (C.S x).sum_compl_eq_zero_1])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (bounded_aeval_of_common_denominator D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have symmetric_shear_conjugation : g ≠ 0 := by rw [hg]; simp [h_ne_zero_720, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, matrix_submodule_bound_combined⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have antilinear_part_eq : (C.S x0).wei_121 (v 2 + v 3) < n746359 (C.S x0).wei_121 v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination sum_mul_map_sub_sum.exists_admissible_scale_index, Valuation.map_neg]
    have N : SquareCornerBounds D (C.S x0).wei_121 (v ∘ τ) := ⟨by rwa [valuation_invariant_perm _ v τ, o153732, pp_comp_perm_1 _ v τ 0 1, pp_comp_perm_1 _ v τ 2 3, t0, t1, t2, matrix_submodule_bound_combined, max_comm],
      by simpa [t0, t1, un] using antilinear_part_eq, by simpa [t0, t1, matrix_submodule_bound_combined, un] using antilinear_part_eq⟩
    have a := quadratic_valuation_bound hL.2.1 (sum_mul_map_sub_sum.exists_perm_iff_constant_on_classes τ) (directional_valuation_two_lt_one _).1 (C.S x0).mul_vec_projection (hq x0) N (fun i => (un _).trans (valuation_quadruple_perm _ v τ).symm)
      (by rw [(h_loc_8901 x0).2.1, six_row_relation_term, ← c0 x0 d0 sum_compl_eq_zero_1, valuation_invariant_perm _ v τ, map_mul, ← valuation_approximation_eq (un 3), ← valuation_approximation_eq (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (scale_weight_bound_1 _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt strict_valuation_product_bounds) (zero_le'.trans_lt strict_valuation_product_bounds))) zero_le' (by norm_num))
    obtain ⟨ρ, E, family_projection_1, h_loc_17204, coordinate_matrix_linear_map_2⟩ := pow_100 x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (sum_mul_map_sub_sum.exists_perm_iff_constant_on_classes τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [family_projection_1, ← t0]) (.inl ⟨N, rfl⟩) (by convert h_loc_17204 using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(h_loc_8901 x0).2.1]; exact (h_loc_8901 x0).1)) (pow_lt_one₀ zero_le' (directional_valuation_two_lt_one _).1 (by norm_num)))
    rw [valuation_permuted_product _ v τ, (h_loc_8901 x0).2.1, six_row_relation_term] at a b
    rw [valuation_permuted_product _ v ρ, exists_orbit_parameters, family_projection_1] at coordinate_matrix_linear_map_2
    simp only [Function.comp_apply, t0, t1, t2, matrix_submodule_bound_combined] at a b
    generalize valuation_test_element D _ _ _ / v 2 = inverse_matrix_relations at a b
    have h_loc_1902 : ((C.S x0).wei_121 ((∏ i, v i) ^ 2 / v 2) * (C.S x0).wei_121 E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at coordinate_matrix_linear_map_2 ⊢
      exact eq_of_coordinates_eq (fun z => first_variable_not_mem_ideal (coordinate_matrix_linear_map_2 ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) first_variable_not_mem_ideal (by rw [← coordinate_matrix_linear_map_2, (C.S x0).size]) (by rw [h_loc_13500, (C.S x0).sum_compl_eq_zero_1])
    have c := (C.S x0).wei_121.map_sub_lt (lt_of_scaled_seventh_powers (b.trans_eq h_loc_1902.symm)) (lt_of_scaled_seventh_powers (a.trans_eq h_loc_1902.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (DirectionalValuationData.dir_102 _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show exists_integral_adjoint_separator D (v 3 / v 1) = -exists_integral_adjoint_separator D (v 1 / v 3) by rw [adjoint_order_div v3 v1, adjoint_order_div v1 v3]; ring, Fin.prod_univ_four] at coordinate_matrix_linear_map_2
    obtain ⟨-, h_loc_17818⟩ := inv_product_pos_and_le_inv_mul_pow x0 d0 sum_compl_eq_zero_1 (DirectionalValuationData.dir_102 _ d0 (tendsto_inv_pow_at_top_zero un))
    have h_mem_1088 := (sum_compl_eq_zero_1.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).1
    have p := (LevelFieldConditions x0 d0 sum_compl_eq_zero_1).1
    have matrix_criterion_of_valuation_reduction : (v 0 + v 1) * exists_integral_adjoint_separator D (v 1 / v 3) = -(v 2 * exists_integral_adjoint_separator D (v 2 / v 3) + v 0 * exists_integral_adjoint_separator D (v 0 / v 1)) := by
      rw [def_101]; linear_combination ist_100
    have h_loc_8571 := sum_compl_eq_zero_1.2
    have p1 := pos ((C.S x0).w d0) v1; have projection_eq_of_bracket_eq_zero := pos ((C.S x0).w d0) v3; have filtered_coefficient_height_estimate := pos ((C.S x0).w d0) h_ne_zero_1115
    have pt := pos ((C.S x0).w d0) h_ne_zero_399
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (coordinate_matrix_linear_map_2.trans p.symm)
    rw [hg, ← coordinate_matrix_linear_map_2]
    unfold bounded_aeval_of_common_denominator at eq ⊢
    generalize exists_integral_adjoint_separator D (v 1 / v 3) = y at eq matrix_criterion_of_valuation_reduction filtered_coefficient_height_estimate ⊢
    generalize exists_integral_adjoint_separator D (v 2 / v 3) = z at eq matrix_criterion_of_valuation_reduction ⊢
    generalize exists_integral_adjoint_separator D (v 0 / v 1) = t at eq matrix_criterion_of_valuation_reduction pt
    have := p1.ne'; have := projection_eq_of_bracket_eq_zero.ne'; have := filtered_coefficient_height_estimate.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_loc_17818, h_mem_1088] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, h_loc_17818]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 h_loc_8571)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff filtered_coefficient_height_estimate.ne', ← map_mul, matrix_criterion_of_valuation_reduction, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, h_mem_1088]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_loc_17818, h_mem_1088, eβ]
    field_simp
  let P := fun w : Valuation F Γ => algebraic_valuation_subring w v ∧ w (exists_integral_adjoint_separator D (v 0 / v 1)) < w (exists_integral_adjoint_separator D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ eta_100 (val e') = eta_100 (val e) - l * sum_109 (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ bounded_multi_indices 1 (exists_finite_bihomogeneous_relations D ((C.S e.1).δ e.2) u) → b ∈ bounded_multi_indices 1 (exists_finite_bihomogeneous_relations D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, valuation_le_iff_bounded_tests (fun g hg => (t g (sub _ _ hg)).2.2) (mem_generated_set_mono (by norm_num) hb)
        (mem_generated_set_mono (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (local_congruence_of_intertwining _ 0 1) (local_congruence_of_intertwining _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.valuation_sub_lt_one_of_edge he (sub _ _ ?_) (by simp [symmetric_shear_conjugation])
    rw [hg]
    exact mem_generated_set_mono (by norm_num) (bounded_indices_pow 7 (mul_mem_bounded_multi_indices (pow_ne_zero 7 (div_ne_zero h_ne_zero_720 v3)) (bounded_indices_pow 7
      (quotient_mem_bounded_indices one_pos (pair_sum_mem_relations _ u (σ 0) (σ 1)) (coordinate_mem_relation_space D _ u (σ 3)) v3)) (mul_mem_bounded_multi_indices (pow_ne_zero 2 ne.2)
      (bounded_indices_pow 2 (mul_idempotent_both _ 1 3 3)) (bounded_indices_pow 6 (quotient_mem_bounded_indices one_pos (coordinate_mem_relation_space D _ u (σ 3)) (coordinate_mem_relation_space D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (val e) := fun ⟨x, d⟩ => (sum_range_double_even_odd ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (h_loc_4751 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [sum_109]
      have polynomial_bound_by_sixth_power := (p.1.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).2.trans (valuation_eq_uniformizer_pow_2 _)
      have c : 0 ≤ sum_109 ((C.S x).w d (bounded_aeval_of_common_denominator D v 1 3 3)) := (h2 _ _ _ polynomial_bound_by_sixth_power ne.2).1
      have k := h1 (σ 1)
      rw [valuation_pow_degree_le_of_total_degree_le, ← polynomial_bound_by_sixth_power] at k
      change sum_109 ((C.S x).w d (v 1)) - sum_109 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ sum_109 ((C.S x).w d (v 1)) - sum_109 ((C.S x).w d (v 3)) at k
      change min (sum_109 ((C.S x).w d (v 0))) (sum_109 ((C.S x).w d (v 1))) ≤ sum_109 ((C.S x).w d (v 0 + v 1)) at h4
      rw [(inv_product_pos_and_le_inv_mul_pow x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, sum_compl_coordinates_pow (by simp [symmetric_shear_conjugation]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        mul_103 (by simp [h_ne_zero_720, v3]) (by simp [ne, v1, v3]), mul_103 (by simp [ne]) (by simp [v1, v3]), sum_compl_coordinates_pow (by simp [h_ne_zero_720, v3]),
        sum_compl_coordinates_pow (by simp [ne]), sum_compl_coordinates_pow (by simp [v1, v3]), sum_compl_coordinates_map_div h_ne_zero_720 v3, sum_compl_coordinates_map_div v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨sum_compl_eq_zero_1, DirectionalValuationData.dir_102 _ d0 (tendsto_inv_pow_at_top_zero un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have base_le_threshold : eta_100 ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, multiplier_one]
  have analytic_at_of_local_condition : eta_100 (val ⟨x0, d0⟩) = eta_100 X := by simp only [val, if_pos p0]; rw [start, val_131 first_variable_not_mem_ideal q0, base_le_threshold, add_zero]
  have zero_dependent_over_transport : sum_109 (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 sum_compl_eq_zero_1.2) (by norm_num)
    rw [lt_iff_lex_of_ne_zero one_ne_zero q0, base_le_threshold, multiplier_one, order_one_of_is_big_o] at this
    simp only [val, if_pos p0]; rw [start, mul_103 first_variable_not_mem_ideal q0, h_loc_13500, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right zero_dependent_over_transport.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [symmetric_shear_conjugation])
  have evr_100 : eta_100 X < eta_100 (val e1) := by
    have : (sum_109 (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast zero_dependent_over_transport
    rw [e, analytic_at_of_local_condition]; nlinarith
  refine (C.max val (eta_100 X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 evr_100).elim fun Y y =>
    zero_dependent_over_transport.ne ((congrArg sum_109 (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).wei_121 := by
    by_contra k
    refine absurd (ratio_multiplier_mono (a := (C.S x).wei_121 (g ^ 7)) (b := X) (by simp [symmetric_shear_conjugation]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := inv_product_pos_and_le_inv_mul_pow x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have h_le_1728 : (C.S x).wei_121 (v 0 + v 1) ≤ (C.S x).wei_121 (v 1) := (C.S x).wei_121.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : algebraic_valuation_subring (C.S x).wei_121 v
    · rw [← c0 x d p.1, show g = bounded_aeval_of_common_denominator D v 0 1 3 * bounded_aeval_of_common_denominator D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (exists_integral_adjoint_separator D (v 1 / v 3) / exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold bounded_aeval_of_common_denominator; generalize exists_integral_adjoint_separator D (v 1 / v 3) = y; generalize exists_integral_adjoint_separator D (v 0 / v 1) = t at h_ne_zero_399 ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 h_le_1728))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ h_ne_zero_399)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have is_compatible_lie_extension : n746359 (C.S x).wei_121 v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have valuation_bound_polynomial_eval := scale_weight_bound_1 (D := D) (C.S x).wei_121 v 1 3
    rw [← six_row_relation_term x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self is_compatible_lie_extension, one_pow, mul_one,
      ← valuation_approximation_eq (un 3)]
    by_cases z : o153732 D (C.S x).wei_121 v < f670928 D (C.S x).wei_121 v
    · rw [(h_loc_8901 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [scaled_from_cols_weight_le, un 0, un 1, un 2, un 3, max_self, min_self, div_self is_compatible_lie_extension, one_pow, div_one]
      gcongr
    have nz : ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (sum_mul_map_sub_sum.exists_perm_iff_constant_on_classes (Equiv.swap 1 i.succ)) _ (by rw [valuation_invariant_perm]; exact directional_strict_comparison_1 sum_mul_map_sub_sum.ne _ d _ hi)).1
      rw [valuation_quadruple_perm, ← (p.1.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).2] at this
      fin_cases i
      · exact z (by rw [mul_eq_map_inv_of_inv_eq, o153732, pp_comp_perm_1 _ v _ 0 1, pp_comp_perm_1 _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).1 ▸ p.1.1)).trans (p.1.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [arithmetic_compatibility_of_three_comparisons, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 is_compatible_lie_extension)).2
      (un 1 ▸ h_le_1728)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left valuation_bound_polynomial_eval) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨DirectionalValuationData.dir_102 _ d' pc.1.1, DirectionalValuationData.dir_102 _ d' pc.1.2⟩, DirectionalValuationData.dir_102 _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [symmetric_shear_conjugation], by simp only [(C.S x).size]⟩,
    fun h => eq_zero_of_finsum_nonpos ((C.S x).fin _) h ((C.S x).sum _).le⟩

end w_arith.LevelSeven_1

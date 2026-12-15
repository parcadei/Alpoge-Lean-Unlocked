import P.ExistsAdjoinCoeffsOfValuationCover_M86487

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

noncomputable def satisfies_polynomial_system_bounded_aeval (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) : F :=
  if algebraic_valuation_subring w v then (if w (exists_integral_adjoint_separator D (v 0 / v 1)) < w (exists_integral_adjoint_separator D (v 0 / v 3)) then (v 3 / v 1) ^ 2 * bounded_aeval_of_common_denominator D v 2 3 1
    else (bounded_aeval_of_common_denominator D v 1 3 3)⁻¹ * bounded_aeval_of_common_denominator D v 0 1 3 ^ 2) else bounded_aeval_of_common_denominator D v 2 3 1

theorem Com_101.sum_mul_log_deriv_ratio_eq_zero {v : Fin 4 → F} (s : Com_101 D v) : exists_integral_adjoint_separator D (v 0 / v 1) = exists_integral_adjoint_separator D (v 0 / v 3) - exists_integral_adjoint_separator D (v 1 / v 3) ∧
    v 0 * exists_integral_adjoint_separator D (v 0 / v 3) + v 1 * exists_integral_adjoint_separator D (v 1 / v 3) + v 2 * exists_integral_adjoint_separator D (v 2 / v 3) = 0 := by
  have h := congrArg D s.exists_admissible_scale_index
  simp only [map_add, map_zero] at h
  simp only [adjoint_order_div (s.ne _) (s.ne _)]
  refine ⟨by ring, ?_⟩
  have := s.ne 0; have := s.ne 1; have := s.ne 2; have := s.ne 3
  field_simp
  linear_combination v 3 * h - D (v 3) * s.exists_admissible_scale_index

theorem ratio_multiplier_mono {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b :=
  ((weight_le_of_valuation_le ha fun z => ha (by simpa [z] using h)).1 h).elim le_of_lt fun c => c.1.le

theorem complex_cancellation {a b c x y z : F} (hb : b ≠ 0) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (h : a * x + b * y + c * z = 0) :
    z = -(b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (1 - (x - y) / x) ^ 6)) / c := by
  have e : 1 - (x - y) / x = y / x := by field_simp; ring
  have f : b * y * (1 - -(a * x ^ 7) / (b * y ^ 7) * (y / x) ^ 6) = b * y + a * x := by field_simp; ring
  rw [e, f, eq_div_iff hc]; linear_combination h

theorem negative_seventh_ratio_identity {a b c d x y t T : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) : (d / b) ^ 2 * (b⁻¹ ^ 2 * (c * (d * (-(b * y * T) / c) ^ 7))) =
    -((d⁻¹ ^ 2 * (b * (d * y ^ 7)))⁻¹ * (d⁻¹ ^ 2 * (a * (b * t ^ 7))) ^ 2 * (T / (t / x) ^ 2) ^ 7) *
      ((d / c) ^ 6 / (-(a * x ^ 7) / (b * y ^ 7)) ^ 2) := by
  first | (field_simp; done) | (field_simp; ring)

theorem valuation_field_property_holds : valuation_estimate_condition := by
  rintro hA hB' hC hD ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C σ x0 ⟨-, ty⟩ m -
  have sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FinitelyIndexedField (C.S x) t := fun x => have ⟨t, h, _⟩ := C.empty_set_condition x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection h.1
  choose q0 hq using hq
  have sum_mul_map_sub_sum := s.exists_perm_iff_constant_on_classes σ
  have auxiliary_polynomial_substitution_1 := fun x d => hL.2.1 K F D u s _ _ _ ((directional_valuation_two_lt_one (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have real_imag_entry_realizations := fun x d k => directional_quadratic_estimate_2 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have LevelFieldConditions := fun x d => dyadic_local_estimate hA hB' hC hD hL sum_mul_map_sub_sum ((directional_valuation_two_lt_one (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) fun k => by
    rw [valued_derivation_permutation_iff σ ((auxiliary_polynomial_substitution_1 x d).2.1 σ), (real_imag_entry_realizations x d k).2]; simp
  have fixed_subfield := fun x => dyadic_local_estimate hA hB' hC hD hL sum_mul_map_sub_sum (directional_valuation_two_lt_one (C.S x)).1 (C.S x).mul_vec_projection (hq x) fun k => by
    rw [valued_derivation_permutation_iff σ ((hL.2.1 K F D u s _ _ _ (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection (hq x)).2.1 σ),
      (real_imag_entry_realizations x (C.differentiable_on_fderiv_apply s hB x).some k).1]; simp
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
  have exists_analytic_extension_3 : ¬ algebraic_valuation_subring (C.S x0).wei_121 v := fun o => nm 3 (fun d =>
    (algebraic_valuation_subring.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum ⟨DirectionalValuationData.dir_102 _ d o.1, DirectionalValuationData.dir_102 _ d o.2⟩).2.trans (valuation_eq_uniformizer_pow_2 _)) m
  obtain ⟨d0, sum_compl_eq_zero_1⟩ : ∃ d, algebraic_valuation_subring ((C.S x0).w d) v := by
    by_contra c; exact nm 1 (fun d => ((LevelFieldConditions x0 d).2 fun o => c ⟨d, o⟩).2.1.trans (valuation_eq_uniformizer_pow_2 _)) m
  have ne : bounded_aeval_of_common_denominator D v 0 1 3 ≠ 0 ∧ bounded_aeval_of_common_denominator D v 1 3 3 ≠ 0 := by
    have := ((LevelFieldConditions x0 d0).1 sum_compl_eq_zero_1).1
    rw [(auxiliary_polynomial_substitution_1 x0 d0).2.1] at this
    constructor <;> intro z <;> exact (auxiliary_polynomial_substitution_1 x0 d0).1 (by rw [← this, z]; simp)
  have h_ne_zero_399 : exists_integral_adjoint_separator D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [bounded_aeval_of_common_denominator, z])
  have h_ne_zero_1115 : exists_integral_adjoint_separator D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [bounded_aeval_of_common_denominator, z])
  have h_ne_zero_673 : exists_integral_adjoint_separator D (v 0 / v 3) ≠ 0 := fun z => ne.2 (by simpa [bounded_aeval_of_common_denominator, z] using (((LevelFieldConditions x0 d0).1 sum_compl_eq_zero_1).2).symm)
  have eval_product_coeff_relation : ∀ x d, algebraic_valuation_subring ((C.S x).w d) v → (C.S x).w d (-(v 0 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7) / (v 1 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7)) = 1 :=
    fun x d o => by
      rw [show -(v 0 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7) / (v 1 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7) = -(bounded_aeval_of_common_denominator D v 0 3 3 / bounded_aeval_of_common_denominator D v 1 3 3) by
        unfold bounded_aeval_of_common_denominator; field_simp, Valuation.map_neg, map_div₀, ((LevelFieldConditions x d).1 o).2, div_self (by simpa using ne.2)]
  have h_ne_zero_1183 : bounded_aeval_of_common_denominator D v 2 3 1 ≠ 0 := by
    intro z
    have z : exists_integral_adjoint_separator D (v 2 / v 3) = 0 := by simpa [bounded_aeval_of_common_denominator, v1, v2, v3] using z
    obtain ⟨x, d, lt⟩ := transform_polynomial_pair 0 1 fun c => h_ne_zero_399 (by rw [exists_integral_adjoint_separator]; exact div_eq_zero_iff.2 (.inl c))
    by_cases o : algebraic_valuation_subring ((C.S x).w d) v
    · have := eval_product_coeff_relation x d o
      rw [show exists_integral_adjoint_separator D (v 0 / v 3) = -(v 1 * exists_integral_adjoint_separator D (v 1 / v 3)) / v 0 by field_simp; linear_combination ist_100 - v 2 * z,
        show -(v 0 * (-(v 1 * exists_integral_adjoint_separator D (v 1 / v 3)) / v 0) ^ 7) / (v 1 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7) = (v 1 / v 0) ^ 6 by
          field_simp, map_pow, pow_eq_one_iff_of_nonneg zero_le' (by norm_num), map_div₀,
        div_eq_one_iff_eq (by simpa)] at this
      exact lt.ne' this
    · exact lt.ne (((LevelFieldConditions x d).2 o).1.trans ((LevelFieldConditions x d).2 o).2.1.symm)
  have z0 : ∀ w, satisfies_polynomial_system_bounded_aeval D w v ≠ 0 := fun w => by unfold satisfies_polynomial_system_bounded_aeval; split_ifs <;> simp [*]
  have dom : ∀ x d, eta_100 ((C.S x).w d (satisfies_polynomial_system_bounded_aeval D ((C.S x).w d) v)) = eta_100 ((C.S x).w d (satisfies_polynomial_system_bounded_aeval D (C.S x).wei_121 v)) ∧
      (C.S x).w d (satisfies_polynomial_system_bounded_aeval D (C.S x).wei_121 v) ≤ (C.S x).w d (satisfies_polynomial_system_bounded_aeval D ((C.S x).w d) v) ∧ (¬ algebraic_valuation_subring (C.S x).wei_121 v → algebraic_valuation_subring ((C.S x).w d) v →
      (C.S x).w d (satisfies_polynomial_system_bounded_aeval D (C.S x).wei_121 v) < (C.S x).w d (satisfies_polynomial_system_bounded_aeval D ((C.S x).w d) v)) := by
    intro x d
    by_cases o : algebraic_valuation_subring (C.S x).wei_121 v
    · have sum_109 : ∀ d, algebraic_valuation_subring ((C.S x).w d) v := fun d => ⟨DirectionalValuationData.dir_102 (C.S x) d o.1, DirectionalValuationData.dir_102 (C.S x) d o.2⟩
      simp only [satisfies_polynomial_system_bounded_aeval, o, sum_109 d, if_true, not_true, false_imp_iff, and_true]
      split_ifs with r tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero
      · exact ⟨rfl, le_rfl⟩
      · have exists_monic_division_degree_bound : ∀ w : Valuation F Γ, w (exists_integral_adjoint_separator D (v 0 / v 1) / exists_integral_adjoint_separator D (v 0 / v 3)) < 1 ↔ w (exists_integral_adjoint_separator D (v 0 / v 1)) < w (exists_integral_adjoint_separator D (v 0 / v 3)) :=
          fun w => by rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 (by simpa))]
        obtain ⟨e0, -, t1, t2⟩ := valuation_eq_one_and_power_bound (C.S x) d (fun d => eval_product_coeff_relation x d (sum_109 d)) ((exists_monic_division_degree_bound _).2 r) fun c => tendsto_inv_pow_at_top_zero ((exists_monic_division_degree_bound _).1 c)
        have e1 := eval_product_coeff_relation x d (sum_109 d)
        generalize hη : exists_integral_adjoint_separator D (v 0 / v 1) / exists_integral_adjoint_separator D (v 0 / v 3) = η at e0 t1 t2
        generalize he : -(v 0 * exists_integral_adjoint_separator D (v 0 / v 3) ^ 7) / (v 1 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7) = e at t1 t2 e1
        generalize hT : 1 - e * (1 - η) ^ 6 = T at t1 t2
        have h23 : exists_integral_adjoint_separator D (v 2 / v 3) = -(v 1 * exists_integral_adjoint_separator D (v 1 / v 3) * T) / v 2 := by
          rw [← hT, ← hη, ← he, def_101]; exact complex_cancellation v1 v2 h_ne_zero_673 h_ne_zero_1115 ist_100
        have id : (v 3 / v 1) ^ 2 * bounded_aeval_of_common_denominator D v 2 3 1 = -((bounded_aeval_of_common_denominator D v 1 3 3)⁻¹ * bounded_aeval_of_common_denominator D v 0 1 3 ^ 2 * (T / η ^ 2) ^ 7) *
            ((v 3 / v 2) ^ 6 / e ^ 2) := by
          unfold bounded_aeval_of_common_denominator; rw [h23, ← hη, ← he]; exact negative_seventh_ratio_identity v0 v1 v2 v3 h_ne_zero_673 h_ne_zero_1115 h_ne_zero_399
        have eta_pos : (C.S x).w d η ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hη ▸ div_ne_zero h_ne_zero_399 h_ne_zero_673))
        have h_loc_5796 : eta_100 ((C.S x).w d η ^ 2) = 0 := by rw [← map_pow, (C.S x).size, map_pow, e0, one_pow, multiplier_one]
        have mixed_anticommutator_eq_scaled_delta : 1 ≤ (C.S x).w d (T / η ^ 2) := by rw [map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 eta_pos)]; exact t1
        have frame_residual : (C.S x).w d (T / η ^ 2) ≠ 0 := (zero_lt_one.trans_le mixed_anticommutator_eq_scaled_delta).ne'
        have ly : eta_100 ((C.S x).w d (T / η ^ 2)) = 0 := by
          have a := val_131 frame_residual eta_pos
          rw [show (C.S x).w d (T / η ^ 2) * (C.S x).w d η ^ 2 = (C.S x).w d T by
            rw [map_div₀, map_pow, div_mul_cancel₀ _ eta_pos], h_loc_5796] at a
          have b := ratio_multiplier_mono eta_pos t1
          have c := ratio_multiplier_mono ((zero_lt_iff.2 eta_pos).trans_le t1).ne' t2
          rw [multiplier_one] at c; linarith
        have shifted_commutator_sandwich_eq_zero : (C.S x).w d ((v 3 / v 2) ^ 6 / e ^ 2) = 1 := by
          rw [map_div₀, map_pow, map_pow, e1, map_div₀, ((sum_109 d).exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).1, div_self (by simpa)]; simp
        have mul_106 : (C.S x).w d ((v 3 / v 1) ^ 2 * bounded_aeval_of_common_denominator D v 2 3 1) =
            (C.S x).w d ((bounded_aeval_of_common_denominator D v 1 3 3)⁻¹ * bounded_aeval_of_common_denominator D v 0 1 3 ^ 2) * (C.S x).w d (T / η ^ 2) ^ 7 := by
          rw [id, map_mul, shifted_commutator_sandwich_eq_zero, mul_one, Valuation.map_neg, map_mul, map_pow]
        rw [mul_106]
        exact ⟨by rw [val_131 (by simp [ne]) (pow_ne_zero _ frame_residual), matrix_bounds_of_pow frame_residual, ly]; simp,
          le_mul_of_one_le_right' (one_le_pow₀ mixed_anticommutator_eq_scaled_delta)⟩
      · exact absurd (DirectionalValuationData.dir_102 (C.S x) d tendsto_inv_pow_at_top_zero) r
      · exact ⟨rfl, le_rfl⟩
    · by_cases sum_109 : algebraic_valuation_subring ((C.S x).w d) v
      swap
      · simp [satisfies_polynomial_system_bounded_aeval, o, sum_109]
      obtain ⟨mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := sum_109.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum
      have analytic_tensor_entry : (C.S x).wei_121 (v 3) = n746359 (C.S x).wei_121 v := valuation_max_four_eq.2 fun j => DirectionalValuationData.weight_gap_mono (C.S x) d (valuation_max_four_eq.1 triple_sub_one_mul_eq_zero j)
      have twm_100 : (C.S x).wei_121 (v 2) = n746359 (C.S x).wei_121 v := valuation_max_four_eq.2 fun j => DirectionalValuationData.weight_gap_mono (C.S x) d (valuation_max_four_eq.1 (mem_subfield_of_algebraic_sequence.trans triple_sub_one_mul_eq_zero) j)
      obtain ⟨-, tez_100, r⟩ := (fixed_subfield x).2 o
      simp only [satisfies_polynomial_system_bounded_aeval, o, sum_109, DirectionalValuationData.dir_102 (C.S x) d (r twm_100 analytic_tensor_entry), if_true, if_false]
      have lt : (C.S x).w d (bounded_aeval_of_common_denominator D v 2 3 1) < (C.S x).w d ((v 3 / v 1) ^ 2 * bounded_aeval_of_common_denominator D v 2 3 1) := by
        rw [map_mul, map_pow, map_div₀]
        exact lt_mul_of_one_lt_left (zero_lt_iff.2 (by simpa))
          (one_lt_pow₀ ((one_lt_div₀ (zero_lt_iff.2 (by simpa))).2 sum_109.2) (by norm_num))
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      rw [(C.S x).size, (C.S x).size, map_mul, map_pow, map_div₀, analytic_tensor_entry.trans tez_100.symm, div_self (by simpa), one_pow, one_mul]
  have chart_density_gluing_bound : ∀ x d, sum_109 ((C.S x).w d (satisfies_polynomial_system_bounded_aeval D ((C.S x).w d) v)) ≤ sum_109 ((C.S x).w d (satisfies_polynomial_system_bounded_aeval D (C.S x).wei_121 v)) := fun x d =>
    (((weight_le_of_valuation_le (by simp [z0]) (by simp [z0])).1 (dom x d).2.1).resolve_left (dom x d).1.not_gt).2
  have flat : ∀ x, (∀ d, 0 ≤ sum_109 ((C.S x).w d (satisfies_polynomial_system_bounded_aeval D ((C.S x).w d) v))) → ∀ d, sum_109 ((C.S x).w d (satisfies_polynomial_system_bounded_aeval D (C.S x).wei_121 v)) = 0 :=
    fun x h => eq_zero_of_finsum_nonpos ((C.S x).fin _) (fun a => (h a).trans (chart_density_gluing_bound x a)) ((C.S x).sum _).le
  obtain ⟨Y, -, h_loc_11384, hY⟩ := C.max (fun e => (C.S e.1).w e.2 (satisfies_polynomial_system_bounded_aeval D ((C.S e.1).w e.2) v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨by simp [z0], by
      rw [(dom x d).1, (dom x d').1, (C.S x).size, (C.S x).size]⟩,
      fun h d' => le_antisymm (flat x h d' ▸ chart_density_gluing_bound x d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have c : ∀ a b : F, a ∈ bounded_multi_indices 1 (exists_finite_bihomogeneous_relations D ((C.S e.1).δ e.2) u) → b ∈ bounded_multi_indices 1 (exists_finite_bihomogeneous_relations D ((C.S e.1).δ e.2) u) →
          ((C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b ↔ (C.S e.1).w e.2 a < (C.S e.1).w e.2 b) := fun a b ha hb => by
        rw [← not_le, ← not_le, valuation_le_iff_bounded_tests (fun g hg => (t g (sub _ _ hg)).2.2) (mem_generated_set_mono (by norm_num) hb)
          (mem_generated_set_mono (by norm_num) ha)]
      have z : satisfies_polynomial_system_bounded_aeval D ((C.S e'.1).w e'.2) v = satisfies_polynomial_system_bounded_aeval D ((C.S e.1).w e.2) v :=
        if_congr (and_congr (c _ _ (mu _ 0) (mu _ 3)) (c _ _ (mu _ 1) (mu _ 3)))
          (if_congr (c _ _ (local_congruence_of_intertwining _ 0 1) (local_congruence_of_intertwining _ 0 3)) rfl rfl) rfl
      rw [z]
      refine C.valuation_sub_lt_one_of_edge he (sub _ _ ?_) n
      unfold satisfies_polynomial_system_bounded_aeval
      split_ifs
      · exact mem_generated_set_mono (by norm_num) (mul_mem_bounded_multi_indices (pow_ne_zero 2 (div_ne_zero v3 v1)) (bounded_indices_pow 2 (quotient_mem_bounded_indices one_pos
          (coordinate_mem_relation_space D _ u (σ 3)) (coordinate_mem_relation_space D _ u (σ 1)) v1)) (mul_idempotent_both _ 2 3 1))
      · exact mem_generated_set_mono (by norm_num) (mul_mem_bounded_multi_indices (inv_ne_zero ne.2) (inv_mem_bounded_indices (mul_idempotent_both _ 1 3 3)) (bounded_indices_pow 2 (mul_idempotent_both _ 0 1 3)))
      · exact mem_generated_set_mono (by norm_num) (mul_idempotent_both _ 2 3 1))
    (fun ⟨x, d⟩ => (sum_range_double_even_odd ⟨x, d⟩).imp_right fun ⟨h1, h2⟩ => by
      by_cases o : algebraic_valuation_subring ((C.S x).w d) v
      swap
      · rw [satisfies_polynomial_system_bounded_aeval, if_neg o]; exact (h2 _ _ _ (((LevelFieldConditions x d).2 o).2.1.trans (valuation_eq_uniformizer_pow_2 _)) h_ne_zero_1183).1
      have polynomial_bound_by_sixth_power := (o.exists_adjoin_coeffs_of_valuation_cover sum_mul_map_sub_sum).2.trans (valuation_eq_uniformizer_pow_2 _)
      have a := congrArg sum_109 ((LevelFieldConditions x d).1 o).1
      rw [(auxiliary_polynomial_substitution_1 x d).2.1, show sum_109 (arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u) = 0 from (ty x).1 d, sum_compl_coordinates_pow (by simp [ne]),
        mul_103 (by simp [ne]) (by simp [ne])] at a
      have b : 0 ≤ sum_109 ((C.S x).w d (bounded_aeval_of_common_denominator D v 0 1 3)) ∧ _ ≤ sum_109 ((C.S x).w d (bounded_aeval_of_common_denominator D v 0 1 3)) := h2 _ _ _ polynomial_bound_by_sixth_power ne.1
      have c : 0 ≤ sum_109 ((C.S x).w d (bounded_aeval_of_common_denominator D v 1 3 3)) := (h2 _ _ _ polynomial_bound_by_sixth_power ne.2).1
      rw [satisfies_polynomial_system_bounded_aeval, if_pos o]
      split_ifs with r
      · have e1 := eval_product_coeff_relation x d o
        have : (C.S x).w d (exists_integral_adjoint_separator D (v 1 / v 3)) = (C.S x).w d (exists_integral_adjoint_separator D (v 0 / v 3)) :=
          Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← def_101])
        rw [map_div₀, div_eq_one_iff_eq (by simp [v1, h_ne_zero_1115]), Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, this] at e1
        have e2 : (C.S x).w d (u (σ 0)) = (C.S x).w d (u (σ 1)) := mul_right_cancel₀ (by simp [h_ne_zero_673]) e1
        have power_growth_estimate_of_le_pow : bounded_aeval_of_common_denominator D v 2 3 3 ≠ 0 := by simpa [bounded_aeval_of_common_denominator, v1, v2, v3] using h_ne_zero_1183
        have g : 0 ≤ sum_109 ((C.S x).w d (bounded_aeval_of_common_denominator D v 2 3 3)) := (h2 _ _ _ polynomial_bound_by_sixth_power power_growth_estimate_of_le_pow).1
        have k := h1 (σ 1)
        simp only [valuation_pow_degree_le_of_total_degree_le, e2, ← polynomial_bound_by_sixth_power] at b k
        rw [show (v 3 / v 1) ^ 2 * bounded_aeval_of_common_denominator D v 2 3 1 = (v 3 / v 1) ^ 4 * bounded_aeval_of_common_denominator D v 2 3 3 by unfold bounded_aeval_of_common_denominator; field_simp, map_mul,
          mul_103 (by simp [v1, v3]) (by simpa), map_pow, sum_compl_coordinates_pow (by simp [v1, v3]), sum_compl_coordinates_map_div v3 v1]
        change sum_109 ((C.S x).w d (v 1)) - sum_109 ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ sum_109 ((C.S x).w d (v 1)) - sum_109 ((C.S x).w d (v 3)) at k
        change _ ∧ sum_109 ((C.S x).w d (v 1)) - sum_109 ((C.S x).w d (v 3)) + (sum_109 ((C.S x).w d (v 1)) - sum_109 ((C.S x).w d (v 3))) - 7 ≤ _ at b
        push_cast at a ⊢; omega
      · rw [← div_eq_inv_mul, sum_compl_coordinates_map_div (pow_ne_zero _ ne.1) ne.2, map_pow, sum_compl_coordinates_pow (by simp [ne])]
        push_cast at a ⊢; omega)
    (e0 := ⟨x0, d0⟩) (by simp [z0]) trivial
  have all := fun d => (congrArg sum_109 (hY ⟨x0, d⟩)).trans h_loc_11384
  have := (((lt_iff_lex_of_ne_zero (by simp [z0]) (by simp [z0])).1 ((dom x0 d0).2.2 exists_analytic_extension_3 sum_compl_eq_zero_1)).resolve_left (dom x0 d0).1.not_gt).2
  rw [flat x0 (fun d => (all d).ge) d0] at this
  exact this.ne (all d0)

end w_arith.LevelSeven_1

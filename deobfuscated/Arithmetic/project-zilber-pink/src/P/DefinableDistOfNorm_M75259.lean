import P.ExistsIntermediateFieldWithIndepGenera_M57783
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

theorem definable_dist_of_norm (ge : product_locus_dimension_bound_1) (exists_rational_intertwiner_of_weight_vanishing : polynomial_group_condition) (exists_subst_hom_preserving_constant : parabolic_automorphism_condition) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) : ideal_point_of_small_linear_coeffs := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, padic_matrix_polynomial_condition V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', valuation_relation_condition m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := scalar_of_preserves_annihilator k'.2.2.1
    rw [← weight_polynomial_eval_one F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : padic_matrix_polynomial_condition V Δ x ((T.recursive_weight_bound F).coeff j) := fun g o s r => by
      have := valuation_comparison_of_transcendental (V := V) (P := (T.recursive_weight_bound F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.eval_mem_of_generators_mem_1 (mem_of_iterate_smul_relation K k.1 o r).1 _ (m.weight_coefficient_mem_algebra a j)) (fun s' r' => by
        rw [Polynomial.eval_map, eval_weight_polynomial, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (aeval_preserves_congruence exists_subst_hom_preserving_constant G k (σ.comp (T.ρ η : T.R →ₐ[Alg_100] T.R)) (fun f => (s1 _).trans (T.eval_smul_transform ..)) (fun b => (s2 1 _ (ideal_tuple_condition_action (m.map_zeta_ratio_inv_action _))).symm ▸
      (mem_series_subring_iff_coeff_mem (S := V.toSubring)).1 (mul_mem (mem_series_subring_iff_coeff_mem.2 ((K η u).2 _ _ _ k' _)) (constant_mem_coordinate_subspace (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.top_bound_le_subgroup_bound bot_le (m.weight_coefficient_mem_algebra a j))) (ideal_tuple_condition_action (recursive_coeff_mem_1 F j)) (fun y I τ c =>
        compatible_lift_of_mem_algebra (τ.comp (T.ρ η⁻¹ : T.R →ₐ[Alg_100] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.weight_coefficient_mem_algebra a j)) (padic_polynomial_condition_action h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [action_inv_apply, s2 j _ (recursive_coeff_mem_1 F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.recursive_weight_bound F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := exists_rational_intertwiner_of_weight_vanishing T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (transfer_derivation_bounds m c I)) = 1}
  choose P p1 p2 projection_eq_of_bracket_eq_zero using fun s : S => exists_common_valuation_denominator (mem_of_iterate_smul_relation K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := exists_field_of_partial_mem_ideal G.1 (fun b => projective_filtration_family m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (projection_eq_of_bracket_eq_zero s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.derivation_of_leibniz_1.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : valuation_relation_condition m V _ I τ' := ⟨mem_of_iterate_smul_relation K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (transfer_bounds_mem_top G c I) (MvPolynomial.aeval (fun b => projective_filtration_family m V (I b)) Q).2) (fun g o s r => by
        have a := m.eval_mem_of_generators_mem_1 (mem_of_iterate_smul_relation K k.1 o r).1 _ (transfer_bounds_mem_top G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (transfer_derivation_bounds m c I)) < 1
        · exact submatrix_rows_mul_1 V e (m.eval_mem_of_generators_mem_1 (mem_of_iterate_smul_relation K k.1 o r).1 _ (Subtype.prop _))
        · exact mul_submatrix_cols V a ((projection_eq_of_bracket_eq_zero ⟨(⟨g, o⟩, s), r, (is_unit_at_iff_valuation_eq_one V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, coeff_single_one_mul_1, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (mul_submatrix_cols V (((weighted_polynomial_degree T m V p G _).2 I τ' k' ⟨_, transfer_bounds_mem_top G c I⟩).1 (.single i 1))
        ((projection_eq_of_bracket_eq_zero s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (projection_eq_of_bracket_eq_zero s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (linear_coeff_aeval ((τ' : T.R →+* ZeroFreePolydisc T ℂ).comp (m.A V ⊤).subtype) (y := fun b => projective_filtration_family m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (projection_eq_of_bracket_eq_zero s _).2 (h _ s.1.1.2 _ s.2.1)))

end finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1

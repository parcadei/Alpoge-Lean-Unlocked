import P.ValuationOperatorBounds_M03121

namespace w_arith.LevelSeven_1.Field
open MvPolynomial w_arith.LevelSeven_1.ExplicitInequalities_1 NumberField Height Module

theorem map_fraction_generators {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (c : Fin 4 → Fin 3 → ℤ) (x y : R) (k : Fin 4) :
    i (polynomial_expression_bound_map_of_monomials c 1 x y k) = polynomial_expression_bound_map_of_monomials c 1 (i x) (i y) k := by simp [polynomial_expression_bound_map_of_monomials]

theorem aeval_zero_map_pair {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) {Ψ : MvPolynomial (Fin 2) ℤ} {x y : R}
    (h : aeval ![x, y] Ψ = 0) : aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl

theorem deg_101 {n J : ℕ} (hn : 3 ≤ n) : 2 * (J + degree_expression_le_exp n) ^ 6 + (J + degree_expression_le_exp n) ^ 3 + degree_expression_le_exp n + (3 * n + 2) + 20 ≤ (J + degree_expression_le_exp n) ^ 7 := by
  have a : 9 * n ≤ degree_expression_le_exp n := Nat.le_self_pow (by norm_num) _
  have b : J + degree_expression_le_exp n ≤ (J + degree_expression_le_exp n) ^ 6 := Nat.le_self_pow (by norm_num) _
  have c : (J + degree_expression_le_exp n) ^ 3 ≤ (J + degree_expression_le_exp n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (J + degree_expression_le_exp n) ^ 6 * 6 ≤ (J + degree_expression_le_exp n) ^ 7 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem number_field_polynomial_criterion_27 : four_term_local_condition := by
  intro e C G G' A hT hL int_109 hC hU h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have wei_121 : 0 ≤ four_term_height s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have polynomial_bound_by_sixth_power : 3 ≤ (e 3 + 3) ^ 3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3 + 3) ^ 3 = n at sh polynomial_bound_by_sixth_power ⊢
  have exists_local_siegel_curve_relations : (5 : ℝ) ≤ scale_dominates_zero n := by exact_mod_cast (by unfold scale_dominates_zero; omega : 5 ≤ scale_dominates_zero n)
  have num : (2 * (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 6 + (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 3 + degree_expression_le_exp n + (3 * n + 2) + 20 : ℝ) ≤ (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 7 := by
    exact_mod_cast deg_101 polynomial_bound_by_sixth_power
  unfold bound
  generalize hS : ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (finrank ℚ F * polynomial_expression_bound_neg_j G n + 1)).sup fun p =>
    A p.1 (exponential_growth_index n) p.2 (2 * scale_dominates_zero n)) = S
  suffices h : logHeight s ≤ 2 * scale_dominates_zero n * four_term_height s + (5 * C 3 (finrank ℚ F) + finrank ℚ F * (2 * scale_dominates_zero n * S *
      (1 + G' (finrank ℚ F * polynomial_expression_bound_neg_j G n) * (1 + polynomial_expression_bound_neg_j G n)))) * (1 + Real.log |(discr F : ℝ)|) +
      finrank ℚ F * (2 * (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 6 + (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 3 + degree_expression_le_exp n + (3 * n + 2) + 20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b : (0 : ℝ) ≤ finrank ℚ F * (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 7 * Real.log |(discr F : ℝ)| := by positivity
    push_cast; linarith
  have p1 : (0 : ℝ) ≤ C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p2 : (0 : ℝ) ≤ finrank ℚ F * (scale_dominates_zero n * S * (1 + G' (finrank ℚ F * polynomial_expression_bound_neg_j G n) * (1 + polynomial_expression_bound_neg_j G n))) *
    (1 + Real.log |(discr F : ℝ)|) := by positivity
  have projection_eq_of_bracket_eq_zero : (0 : ℝ) ≤ finrank ℚ F * (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 6 := by positivity
  have transpose_mul_form_eq_form_mul : (0 : ℝ) ≤ finrank ℚ F * (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 3 := by positivity
  have closed_pair_orbit_bound : (0 : ℝ) ≤ finrank ℚ F * degree_expression_le_exp n := by positivity
  have mul_vec_mem : (0 : ℝ) ≤ finrank ℚ F * n := by positivity
  have meromorphic_data := mul_le_mul_of_nonneg_right exists_local_siegel_curve_relations wei_121
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, cont_diff_at_smul_fderiv_apply, commuting_span_involution_bound⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx : logHeight₁ x = finrank ℚ F * ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z : Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f cont_diff_at_smul_fderiv_apply z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f cont_diff_at_smul_fderiv_apply commuting_span_involution_bound
  obtain ⟨E, _, _, affine_product_remainder_le, r', -, Φ', h_analytic_55, cert⟩ := h_loc_9582 F n Ψ c s b x y fr G f int_109 cont_diff_at_smul_fderiv_apply ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine abv_100 _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (aeval_zero_map_pair _ ?_) (funext (map_fraction_generators (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ affine_product_remainder_le.1)
  have weighted_polynomial_value : Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.minimal_relation_of_independent_eval, fr.inf, fr.sum, fr.exists_theta_mem_mul_with_smul_identity,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, map_fraction_generators], aeval_zero_map_pair i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, h_analytic_55, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact weighted_polynomial_value.point.2.2
  have blo_106 : Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have exists_monic_division_degree_bound := h_loc_5274 M n Ψ c _ _ _ _ weighted_polynomial_value (polynomial_expression_bound_neg_j G n) f _ cont_diff_at_smul_fderiv_apply hj (h_loc_102 n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) blo_106
  have ae : Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f cont_diff_at_smul_fderiv_apply.1 (exponential_growth_index n) _ (2 * scale_dominates_zero n) cont_diff_at_smul_fderiv_apply.2.2 M rfl (i x) (ae ▸ blo_106)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at exists_monic_division_degree_bound ln
  rcases exists_monic_division_degree_bound with exists_monic_division_degree_bound | exists_monic_division_degree_bound
  · have := mul_le_mul_of_nonneg_left exists_monic_division_degree_bound d0.le
    linarith
  have exists_uniform_length_of_degree_growth : 0 ≤ Real.log |(discr M : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1 : (A f.natDegree (exponential_growth_index n) (finrank ℚ M) (2 * scale_dominates_zero n) : ℝ) * (1 + Real.log |(discr M : ℝ)|) ≤
      S * ((1 + G' (finrank ℚ F * polynomial_expression_bound_neg_j G n) * (1 + polynomial_expression_bound_neg_j G n)) * (1 + Real.log |(discr F : ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p : ℕ × ℕ => A p.1 (exponential_growth_index n) p.2 (2 * scale_dominates_zero n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 cont_diff_at_smul_fderiv_apply.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g : (0 : ℝ) ≤ G' (finrank ℚ F * polynomial_expression_bound_neg_j G n) := by positivity
    have a := mul_le_mul_of_nonneg_left affine_product_remainder_le.2 g
    have b : (0 : ℝ) ≤ G' (finrank ℚ F * polynomial_expression_bound_neg_j G n) * polynomial_expression_bound_neg_j G n * Real.log |(discr F : ℝ)| := by positivity
    have := sM.2
    linarith
  have is_compatible_lie_extension : (0 : ℝ) ≤ scale_dominates_zero n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) is_compatible_lie_extension
  have a3 := mul_le_mul_of_nonneg_left (hlo_156 F M i s p.2.1) is_compatible_lie_extension
  have le_one_sub_inv_mul : (scale_dominates_zero n : ℝ) * (1 / (((2 * scale_dominates_zero n : ℕ) : ℝ) + 1)) * ht x ≤ 1 / 2 * ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at exists_monic_division_degree_bound
  have iterate_two_pow_le_ack : ht x ≤ 2 * (scale_dominates_zero n * (four_term_height s / finrank ℚ F)) + 2 * (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 6 + 2 * (scale_dominates_zero n * (S *
      ((1 + G' (finrank ℚ F * polynomial_expression_bound_neg_j G n) * (1 + polynomial_expression_bound_neg_j G n)) * (1 + Real.log |(discr F : ℝ)|)))) := by linarith
  have iterate_ack_le_higher_ack := mul_le_mul_of_nonneg_left iterate_two_pow_le_ack d0.le
  have a7 : finrank ℚ F * (scale_dominates_zero n * (four_term_height s / finrank ℚ F)) = scale_dominates_zero n * four_term_height s := by field_simp
  linarith

end w_arith.LevelSeven_1.Field

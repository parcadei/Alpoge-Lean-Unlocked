import P.EvalTwoRelationOfAlgebraicCoefficients_M94263

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V Module WithZero LaurentSpan
open scoped Classical LaurentSeries

namespace ValuationFiltration
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → PadicComplexValuation K L}

theorem cusp_derivation_estimate (h : SpanAbsoluteValueBounds) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : TranscendentalPlaceData W f Q) (ht : ν.IsMeromorphicUnitAtCusp) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (blo_104 : weighted_moment_condition (Q i) (integral_mul_sum_sub_pow_eq_zero (Q i) f) J) {d : Derivation K L L} {C : Isr_100 K L} (hd : d ≠ 0)
    (hC : frame_valuation_condition_1 d C) {n : ℕ} (hn : 2 * prime_matrix_condition_of_siegel_geometry K L ≤ n + 1) {φ : L} (hφ : φ ∈ galois_double_theta_translate C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := h.finite_span_bound K L W hW f m Q ν ht i
  have pair_eq_code_of_equality := shifted_factor_product_ne_zero hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.sum_abs_log_finite_places_le i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, pair_eq_code_of_equality] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have map_zeta_ratio_inv_action : (ν.sum_abs_log_finite_places_le i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport : z ∈ galois_double_theta_translate (C + exists_monic_division_degree_bound K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine mul_mem_divisor_space_add hφ ((mem_divisor_space_iff_1 (inv_ne_zero pair_eq_code_of_equality)).2 ?_)
    rw [← deriv_mul_eventually (inv_ne_zero pair_eq_code_of_equality) pair_eq_code_of_equality, inv_mul_cancel₀ pair_eq_code_of_equality, degree_eq_zero_iff_constant.2 ⟨1, map_one _⟩]
  have padic_field_derivation : ∀ P, frobenius_lift_compatibility ν i P → (C + exists_monic_division_degree_bound K (d f)) P = 0 := fun P hP => by
    have := (valuation_derivative_uniformizer_1 hd P (transpose_mul_form_eq_form_mul P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, local_order_eq_valuation_exponent, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, this, neg_add_cancel]
  have c := h.counting_data K L W hW f m Q ν ht i _ z sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport map_zeta_ratio_inv_action padic_field_derivation
  rw [map_add, total_degree_pderiv_le_4, (hC.iff_exists_bounded_block_data hd).finrank_adjoin_le_card_of_galois_labels.1] at c
  have r : ∀ P, frobenius_lift_compatibility ν i P → P.1 z ≤ exp 0 := fun P hP => padic_field_derivation P hP ▸ mem_divisor_space_iff.1 sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport P
  obtain ⟨c1, c2⟩ := h.finite_span_absolute_bound K L W hW f m Q ν ht i J blo_104 z
    ((projection_eq_of_bracket_eq_zero z).2 ⟨((ν.sum_abs_log_finite_places_le i).1.V.valuation_le_one_iff z).1 map_zeta_ratio_inv_action.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent _ ((ν.sum_abs_log_finite_places_le i).1.residue_ne_zero_iff_valuation_eq_one.2 map_zeta_ratio_inv_action), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := this
  have eventually_eq_of_equal_invariants : 0 ≤ j := by
    by_contra t
    rw [(((h.finite_span_bound_2 K L _ _).2 J blo_104 z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at deriv_eq_sub_base_value
    simp at deriv_eq_sub_base_value
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, coeff_map_smul, coeff_map_smul, map_mul, map_mul, Int.toNat_of_nonneg eventually_eq_of_equal_invariants]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans deriv_eq_sub_base_value) _

end ValuationFiltration

theorem local_germ_data_of_span_bounds (h : SpanAbsoluteValueBounds) : FiniteSpanBounds.LocalGermData := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J blo_104 k hk
  rcases k with _ | n
  · refine ⟨1, mem_divisor_space_iff.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := exists_minimal_prime_separators (k := K) (F := L)
  obtain ⟨d, d1⟩ := weighted_submodule_valuation_condition t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := exists_frame_of_nonzero_derivation hd
  obtain ⟨a, a1, a2⟩ := h.bombieri_lang_height_condition_23 K (galois_double_theta_translate C) W n (eval_two_relation_of_algebraic_coefficients J (d f) C n) (fun j => eval_two_relation_of_algebraic_coefficients J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((ValuationFiltration.cusp_derivation_estimate h hW ν ht i blo_104 hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := h.scheme_integrality_condition_1 K L _ _ J blo_104 d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, expansion_eq_div_coeff, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have unit_equation_ratio_height_le : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [determinant_product_equations_of_fintype]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem map_zeta_ratio_inv_action (mem_divisor_space_iff.2 fun P => (valuation_algebra_map_le_one_3 P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : Isr_100 K L) ≤ _) P
  · have := determinant_product_equations_of_fintype (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, coeff_constant_of_ne_zero, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, coeff_constant_of_ne_zero, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.finite_span_bound_2 K L _ _).2 J blo_104 z).1 _).1 (by simpa using mem_divisor_space_iff.1 map_zeta_ratio_inv_action (Q i)) l t]
      exact W.zero_mem
    · have := unit_equation_ratio_height_le ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end w_arith.UniformTestBounds.FiniteSpanBounds

module
public import P.SquareCornerBounds_M52033

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}
variable [IsAlgClosed k] [Mie_100 k L] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

open Classical in
theorem DegreePreservingParameter.exists_small_residue_lift {t : L} (ht : R.DegreePreservingParameter t) (hg : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility)
    {P : PadicComplexValuation k L} {Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1) :
    ∃ a ∈ valuation_subalgebra k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.exists_surjective_residue_map_1 a ≠ 0 ∧
      Q.valuation_pow_degree_le_of_total_degree_le (R.exists_surjective_residue_map_1 a) = if R.SquareCornerBounds t P Q then 1 else 0 := by
  have h_le_4259 : t ∈ R.W := ht.mem
  have h_loc_13370 : t ∈ valuation_subalgebra k t := local_profiles_le_one.2 fun _ h => h
  by_cases wed_100 : P.ev t ∈ R.base_valuation_subring
  · obtain ⟨Q', hQ'⟩ := ht.integral_polynomial_extension_lemma hg hP wed_100
    have analytic_polynomial_condition_of_special_linear : R.exists_surjective_residue_map_1 t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := exists_prescribed_valuation_exponents ht.transcendental hQ'.residue_factor_le_one
    obtain ⟨b, h_mem_701, hne_101, h_mem_415, h_le_3715⟩ := hm m₀ le_rfl {Q}
    have h_mem_1103 : b ∈ valuation_subalgebra analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 t) := ((mem_pole_space_iff analytic_polynomial_condition_of_special_linear m₀).1 h_mem_701).1
    obtain ⟨f, h_mem_1463, h_mem_1994, hfb⟩ := ht.exists_valuation_subalgebra_lift hg h_mem_1103
    have hPf : P.1 f ≤ 1 := local_profiles_le_one.1 h_mem_1463 P hP
    have exi_115 : P.ev f ∈ R.base_valuation_subring := ht.eval_mem_weight_filtration h_mem_1463 h_mem_1994 hP wed_100
    have h_loc_17032 : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 exi_115
    have h_lt_1062 : Q'.1 b < 1 := (Q'.valuation_factor_pos_of_finite hne_101).1 (by rw [h_mem_415]; exact one_pos)
    have hres : R.exists_surjective_residue_map_1 (f - algebraMap k L (P.ev f)) = b := by
      rw [residue_factorization_sub h_mem_1994 h_loc_17032, constant_growth_compatible, ← hQ'.residue_eval_compat f h_mem_1463 h_mem_1994, hfb,
        (Q'.ev_eq_zero_iff_valuation_lt_one h_lt_1062.le).2 h_lt_1062, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem h_mem_1463 (Subalgebra.algebraMap_mem _ _), sub_mem h_mem_1994 h_loc_17032,
      P.from_spec_eval_of_is_affine_open hPf, by rw [hres]; exact hne_101, ?_⟩
    rw [hres]
    by_cases h_loc_969 : Q = Q'
    · subst h_loc_969
      rw [ite_eq_left hQ', h_mem_415]
    · have hn : ¬R.SquareCornerBounds t P Q := fun h => h_loc_969 (ht.square_corner_unique hg h hQ')
      rw [ite_eq_right hn, h_le_3715 Q (Finset.mem_singleton_self _) h_loc_969, Finsupp.smul_apply,
        negative_part_eq_zero_iff_valuation_le_one.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => wed_100 (e ▸ zero_mem _)
    have h_loc_17032 : algebraMap k L (P.ev t) ∉ R.W := fun h => wed_100 (ValuationSubring.mem_comap.2 h)
    have h_lt_197 : R.induced_real_valuation (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.induced_real_valuation.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => h_loc_17032 (mem_iff_valuation_le_one.2 h))
    have h_mem_1020 : algebraMap k L (P.ev t)⁻¹ ∈ R.W := mem_iff_valuation_le_one.2 h_lt_197.le
    have h_mem_1522 : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem h_mem_1020 h_le_4259
    have height_bound_prod : R.exists_surjective_residue_map_1 (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [residue_eq_zero_iff_val_lt_one h_mem_1522, map_mul]
      exact mul_lt_one_of_lt_of_le h_lt_197 (mem_iff_valuation_le_one.1 h_le_4259)
    have hres : R.exists_surjective_residue_map_1 (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [residue_factorization_sub (one_mem _) h_mem_1522, height_bound_prod, prime_local_projector_one, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) h_loc_13370),
      sub_mem (one_mem _) h_mem_1522, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.from_spec_eval_of_is_affine_open hP
    · rw [ite_eq_right fun h => wed_100 h.eval_mem_weight_filtration, hres]
      simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]

theorem PointTransferHypotheses.exists_compatible_place_parameter (h : R.PointTransferHypotheses) : ∃ sp : PadicComplexValuation k L → PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility, ∀ Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility, ∃ t : L,
    R.DegreePreservingParameter t ∧ Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1 ∧ ∀ P, R.SquareCornerBounds t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.exists_dedekind_data
  have hg := h.integral_basis_comparison
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, residue_mul_eq_zero]; exact isAlgebraic_zero)
  have h_ne_zero_1150 : R.exists_surjective_residue_map_1 x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have h_loc_2851 : ∀ P : PadicComplexValuation k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.ev_mul_congr h1 h2, mul_inv_cancel₀ hx0]
    exact P.eval_eq_quadratic_remainder (by simp)
  have key : ∀ P : PadicComplexValuation k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.base_valuation_subring := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have exi_115 : P.ev x ∉ R.base_valuation_subring := fun h2 => hP ⟨h1, h2⟩
      have eva_108 : P.ev x ≠ 0 := fun e => exi_115 (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => eva_108 ((P.ev_eq_zero_iff_valuation_lt_one h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (h_loc_2851 P h1 hxi)]
      exact (R.base_valuation_subring.mem_or_inv_mem _).resolve_left exi_115
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.ev_eq_zero_iff_valuation_lt_one hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : PadicComplexValuation k L, ∃ Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility, (P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring → R.SquareCornerBounds x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring) → R.SquareCornerBounds x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring
    · obtain ⟨Q, hQ⟩ := hx.integral_polynomial_extension_lemma hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.exi_104.integral_polynomial_extension_lemma hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp commuting_matrix_polynomial_relation using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.exists_surjective_residue_map_1 x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.square_corner_unique hg ((commuting_matrix_polynomial_relation P).1 ⟨hPQ.le_one, hPQ.eval_mem_weight_filtration⟩) hPQ⟩
  · have hQi : Q.1 (R.exists_surjective_residue_map_1 x⁻¹) < 1 := by
      rw [residue_factorization_inv]
      exact (Q.1.one_lt_val_iff h_ne_zero_1150).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.exi_104, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.base_valuation_subring) := by
      rintro ⟨h1, h2⟩
      have hmul := h_loc_2851 P h1 hPQ.le_one
      have h0 : R.constant_growth_data (P.ev x⁻¹) = 0 := by
        rw [← hPQ.residue_eval_compat x⁻¹ (local_profiles_le_one.2 fun _ h => h) hx.exi_104.mem]
        exact (Q.ev_eq_zero_iff_valuation_lt_one hQi.le).2 hQi
      have e := congrArg R.integer_to_subring
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.eval_mem_weight_filtration⟩ : R.base_valuation_subring) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← constant_growth_eq_integer_map, ← constant_growth_eq_integer_map] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.eval_mem_weight_filtration⟩ : R.base_valuation_subring) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.exi_104.square_corner_unique hg ((commuting_matrix_polynomial_relation P).2 hn) hPQ

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1

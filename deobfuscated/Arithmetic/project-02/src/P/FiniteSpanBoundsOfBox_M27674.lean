import P.Bounded_M84505
import P.ExistsAnalyticInverseAdd_M67620

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing IntegralValuedExtension
open scoped Classical

theorem finite_span_bounds_of_box (h : SpanBoxParametrization) : FiniteSpanBounds.period_witness_condition := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : UniformGenerationHypotheses := h.toUniformGenerationHypotheses
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → PadicComplexValuation K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, finset_spec, s₀⟩ := exists_common_denominator_finset g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := exists_meromorphic_unit_at_cusp_1 g hW finset_spec s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.finite_span_bound K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.finite_span_bound_2 K L (Q 0) (integral_mul_sum_sub_pow_eq_zero (Q 0) f)
  obtain ⟨J, blo_104⟩ := e1.1 o
  choose! z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le using h.number_field_abs_value_data K L W hW f _ Q ν ht 0 J blo_104
  have ins := fun k hk => h.submodule_matrix_data K L W hW f _ Q ν ht 0 J blo_104 k _ (map_zeta_ratio_inv_action k hk) (unit_equation_ratio_height_le k hk)
  have e : exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q 0)) = absolute_value_subring_1 ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, tez_100, twm_100, bracket_quadratic_form_le, sys⟩ := h.system K L W hW f ν.tr (Q 0) (integral_mul_sum_sub_pow_eq_zero (Q 0) f)
    (fun c => by simp [c, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * prime_matrix_condition_of_siegel_geometry K L) (4 * prime_matrix_condition_of_siegel_geometry K L + 1)).image fun k => z k * integral_mul_sum_sub_pow_eq_zero (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at twm_100
  obtain ⟨η, h_le_2666, h_le_4011, eta_pos, h_le_4886, eta_lt_quarter⟩ := h.singular_etale_chart K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.integral_valuation_test K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, integral_mul_sum_sub_pow_eq_zero (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (twm_100 i)).2 _ e, sys, fun k hk => ⟨map_zeta_ratio_inv_action k hk.1,
    tez_100 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (twm_100 i)).1, bracket_quadratic_form_le, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.box_parametrization_principle_1 K L W hW f _ Q ν ht st d C hd hC η (theta_translate_mono ?_ h_le_2666) h_le_4011⟩
  · have := (e2 J blo_104 (z k)).2.1 k (by simpa using mem_divisor_space_iff.1 (map_zeta_ratio_inv_action k hk.1) (Q 0))
    rw [zpow_natCast, determinant_product_equations_of_fintype k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at h_le_2666
  · have : d (integral_mul_sum_sub_pow_eq_zero (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact valuation_of_nonzero_constant_coeff eta_pos (le h_le_4886) (le eta_lt_quarter)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end w_arith.UniformTestBounds.FiniteSpanBounds

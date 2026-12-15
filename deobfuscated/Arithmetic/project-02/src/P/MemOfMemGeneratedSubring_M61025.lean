import P.Bounded_M84505
import P.ReducePrimePowMul_M69557

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing

namespace ValuationRingsIntegrality
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem mem_of_mem_generated_subring {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ exists_column_choice_for_det_product W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem invariant_sub_algebra_map [IsAlgClosed K] [Mie_100 K L] (P : PadicComplexValuation K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    integral_mul_sum_sub_pow_eq_zero P f = integral_mul_sum_sub_pow_eq_zero P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.eval_eq_quadratic_remainder (by
    rw [map_add, ← sub_sub]
    exact P.from_spec_eval_of_is_affine_open h)
  rw [integral_mul_sum_sub_pow_eq_zero, e, map_add, ← sub_sub]

end ValuationRingsIntegrality

theorem absolute_value_bound_of_analytic_span (h : AnalyticSpanHypotheses) : FiniteSpanBounds.absolute_value_condition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν inertia_action_of_finite_order i
  obtain ⟨ist_101, ite_101, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.coordinate_mem i
  have lw := h.integral_valuation_test K L W hW f ν.tr
  have lb := lw _ (hb (ν.sum_abs_log_finite_places_le i)).1
  have hQ : frobenius_lift_compatibility ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = absolute_value_subring_1 ν i → b = ν.sum_abs_log_finite_places_le i := fun b finset_condition_4 e =>
    by_contra fun ne => ν.off i (huniq _ b on finset_condition_4 e.symm (Ne.symm ne)).1
  have combine_algebra_blocks : ∀ z ∈ absolute_value_subring_1 ν i, z ∈ (ν.sum_abs_log_finite_places_le i).1.V ∧ (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have ad_commutes_with_local_operators : ∀ P, frobenius_lift_compatibility ν i P → ∀ z ∈ absolute_value_subring_1 ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, frobenius_lift_compatibility ν i P → ∀ z ∈ absolute_value_subring_1 ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(ad_commutes_with_local_operators P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(combine_algebra_blocks z hz).1, s⟩))).2⟩
  have trace_minimizer_condition : ∀ z, z ∈ absolute_value_subring_1 ν i ↔ z ∈ (ν.sum_abs_log_finite_places_le i).1.V ∧ ∀ P : PadicComplexValuation K L, frobenius_lift_compatibility ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(combine_algebra_blocks z hz).1, fun P e => (ad_commutes_with_local_operators P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.sum_abs_log_finite_places_le i)).1 ((hb _).2 f).1 z (fun b finset_condition_4 e => only b finset_condition_4 e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := inertia_action_of_finite_order.1 (ν.sum_abs_log_finite_places_le i) (.inr ⟨i, rfl⟩)
  have scale_by_seven_fifths : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have tendsto_inv_pow_at_top_zero : (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at o
  have lt : (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error (f - algebraMap K L a)) < 1 := (PadicComplexValuation.valuation_factor_pos_of_finite _ tendsto_inv_pow_at_top_zero).1 (by omega)
  have definable_iterate_growth_bounds : f - algebraMap K L a ∈ (ν.sum_abs_log_finite_places_le i).1.V := sub_mem on.1 (((ν.sum_abs_log_finite_places_le i).1.above a).2 scale_by_seven_fifths)
  have fb : f ∈ (ν.sum_abs_log_finite_places_le i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨definable_iterate_growth_bounds, lt.le⟩) (((hb (ν.sum_abs_log_finite_places_le i)).1 a).2 scale_by_seven_fifths)
    rwa [sub_add_cancel] at this
  have h_mem_1919 : ∀ c ∈ W, algebraMap K L c ∈ absolute_value_subring_1 ν i := fun c hc => ValuationRingsIntegrality.mem_of_mem_generated_subring fb (algebra_map_mem_gen_1 hc)
  have reindex_cast_complex : f ∈ absolute_value_subring_1 ν i := ValuationRingsIntegrality.mem_of_mem_generated_subring fb (coordinate_mem_generated_field rfl)
  have ce : ∀ P, frobenius_lift_compatibility ν i P → ∀ z ∈ absolute_value_subring_1 ν i, integral_mul_sum_sub_pow_eq_zero P z ∈ absolute_value_subring_1 ν i := fun P e z hz =>
    sub_mem hz (h_mem_1919 _ (ad_commutes_with_local_operators P e z hz).2)
  have h_loc_19708 := sub_mem reindex_cast_complex (h_mem_1919 a scale_by_seven_fifths)
  have red : ∀ P, frobenius_lift_compatibility ν i P → (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error (integral_mul_sum_sub_pow_eq_zero P f) = (ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ad_commutes_with_local_operators P e _ h_loc_19708
      rw [ValuationRingsIntegrality.invariant_sub_algebra_map P a bracket_quadratic_form_le, integral_mul_sum_sub_pow_eq_zero, (ν.sum_abs_log_finite_places_le i).1.red_sub definable_iterate_growth_bounds (((ν.sum_abs_log_finite_places_le i).1.above _).2 definable_formula_exists_arrays),
        (ν.sum_abs_log_finite_places_le i).1.map_algebra_map_eq_algebra_map_residue ⟨_, definable_formula_exists_arrays⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ h_loc_19708).2 lt)), map_zero, sub_zero]
  have par := fun P (e : frobenius_lift_compatibility ν i P) => ((h.exists_theta_mem_mul_with_smul_identity K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f reindex_cast_complex)
    (by rw [red P e, o]) (P.from_spec_eval_of_is_affine_open (ad_commutes_with_local_operators P e f reindex_cast_complex).1)
  have away : ∀ P, frobenius_lift_compatibility ν i P → P ≠ Q i → P.1 (integral_mul_sum_sub_pow_eq_zero (Q i) f) = 1 := fun P e ne =>
    (ad_commutes_with_local_operators P e _ (ce _ hQ f reindex_cast_complex)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f reindex_cast_complex, by rw [red _ hQ, o]⟩, only, trace_minimizer_condition,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(ad_commutes_with_local_operators _ hQ z hz).2, (trace_minimizer_condition _).2 ⟨?_, fun P e => ?_⟩, (combine_algebra_blocks z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.coordinate_mem j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.sum_abs_log_finite_places_le i).1.residue_ne_zero_iff_valuation_eq_one.1 ((red _ hQ).trans_ne tendsto_inv_pow_at_top_zero),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (combine_algebra_blocks _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have def_101 := (par _ hQ).1
      have u0 : integral_mul_sum_sub_pow_eq_zero (Q i) f ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at def_101
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).valuation_eq_exp_neg_valuation_exponent u0, def_101]
      exact ValuationExtension_1.valuation_comparison_of_uniformizer.1 ((Q i).from_spec_eval_of_is_affine_open (ad_commutes_with_local_operators _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (ad_commutes_with_local_operators P e _ (ce _ hQ z hz)).1

end w_arith.UniformTestBounds.FiniteSpanBounds

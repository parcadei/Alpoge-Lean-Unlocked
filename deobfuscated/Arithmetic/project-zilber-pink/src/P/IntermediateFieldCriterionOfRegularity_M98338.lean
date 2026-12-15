import P.LinearFactorPowDvdOfWeightGap_M12222
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix Finset valuative_approximation RootCorootAxioms
open L (ad_mul_vec_eq_neg_swap ad_mul_vec_eq_commutator ad_smul_of_comm_ring ad_zero_2 matrix_to_derivation_polynomial)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) {e : transform_compatible n K} {s y : complex_coordinate_condition n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : IrreducibleChartCriterion R e)
include h
omit h
theorem intermediate_field_criterion_of_regularity [PolynomialMethods.T.Sc] (quadratic_form_eq_neg_trace : differential_regularity) : finite_scale_index.finitary_prime_condition.T.local_conjugate_weight_compatibility := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d cont_diff_at_smul_fderiv_apply sl t z o ta a0 complex_linear_part_basis norm_sub_real_le_one_add_im => by
  have := (quadratic_form_eq_neg_trace n n L L K T R e e e d d ⟨cont_diff_at_smul_fderiv_apply, cont_diff_at_smul_fderiv_apply, cont_diff_at_smul_fderiv_apply.1, rfl, fun a => (cont_diff_at_smul_fderiv_apply.2.2.1 _ (by rw [mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1])).symm⟩ sl).2.2
  have h : IrreducibleChartCriterion R e := ⟨cont_diff_at_smul_fderiv_apply, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨cont_diff_at_smul_fderiv_apply.1, cont_diff_at_smul_fderiv_apply.2.1, fun a w => ⟨cont_diff_at_smul_fderiv_apply.2.2.1 a w, exists_maximal_ideal_of_valuation cont_diff_at_smul_fderiv_apply w⟩⟩
  choose v _ q using (conjugate_matrix_action_bound R ta).1 norm_sub_real_le_one_add_im
  obtain ⟨x, exists_nonarchimedean_product_approximation, u, ex, le_pow_of_exponent_le, ⟨k, w, h_loc_6929⟩, mollify_support_and_fderiv⟩ := h.top t z o ta q
  have polynomial_family_relation_of_det_bound : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.polynomial_family_relation_of_det_bound k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.isolate_weight_component s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, exi_122, evr_100⟩ := A
    have m := siegel_geometry_of_local_estimates R ta (exi_122 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨complex_linear_part_basis, b, b, h.annihilate_creation_prod_of_vanish (sub_mem exists_nonarchimedean_product_approximation (h.specialize_integer_variables.1 x exists_nonarchimedean_product_approximation)) fun k p => by rw [map_sub, h.aeval_option_map_of_fixed p exists_nonarchimedean_product_approximation, sub_self], a0,
      (R.proj_comp_smul_add β).1⟩, ⟨norm_sub_real_le_one_add_im, (conjugate_matrix_action_bound R exists_nonarchimedean_product_approximation).2 fun k => ⟨_, (le_pow_of_exponent_le k).1.trans (by norm_num), (le_pow_of_exponent_le k).2⟩, wei_121 R ta exists_nonarchimedean_product_approximation, m, m⟩,
      fun y i j p p1 p2 frame_residual i0 => ?_, fun _ => siegel_geometry_of_local_estimates R exists_nonarchimedean_product_approximation (evr_100 ▸ (le_pow_of_exponent_le β).2), False.elim⟩, ⟨ta, exists_nonarchimedean_product_approximation, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, complex_linear_part_basis, a0, norm_sub_real_le_one_add_im⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => mem_lo_of_mem_wt_of_le l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 frame_residual i0
    rw [f a ta i _ p1 (q k), f x exists_nonarchimedean_product_approximation j _ p2 (le_pow_of_exponent_le k).2]
    exact ⟨(le_pow_of_exponent_le k).1, fun _ => mollify_support_and_fderiv k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b exi_122 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, exi_122, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.polynomial_family_relation_of_det_bound β b).1, by rw [polynomial_family_relation_of_det_bound a ta v q, exi_122, neg_zero], (polynomial_family_relation_of_det_bound x exists_nonarchimedean_product_approximation u (fun k => (le_pow_of_exponent_le k).2) β).trans z⟩
    have := abs_le.1 (le_pow_of_exponent_le β).1
    omega
  obtain ⟨β, b, exi_122⟩ := h.projective_line_zero_count w exists_nonarchimedean_product_approximation le_pow_of_exponent_le
  obtain ⟨g, tg, eg, padic_group_element, h_le_4179⟩ := h.mul exists_nonarchimedean_product_approximation le_pow_of_exponent_le
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have symmetric_shear_conjugation : g ≠ 0 := fun z => mul_ne_zero N.ne' h_loc_6929 (Int.cast_eq_zero.1 ((h_le_4179 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.polynomial_family_relation_of_det_bound β b
  have evr_100 : u (R.polynomial_family_relation_of_det_bound β) = 0 := by rw [polynomial_family_relation_of_det_bound x exists_nonarchimedean_product_approximation u fun k => (le_pow_of_exponent_le k).2, exi_122, neg_zero]
  have aeval_tower_eq_eval_map : e *ᵥ R.c β = R.c β := exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => siegel_geometry_of_local_estimates R tg (by rw [h_le_4179 k w, z, mul_zero])
  replace padic_group_element := Adj_101.integral_matrix_realization_mono_2 padic_group_element hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [aeval_tower_eq_eval_map, sub_self, ad_zero_2, zero_mul], symmetric_shear_conjugation, (R.proj_comp_smul_add β).1⟩,
    ⟨padic_group_element, b'.2.1, wei_121 R tg (eq_zero_of_forall_lie_eq_zero R β), z0 β b exi_122, z0 _ b'.1 evr_100⟩, fun y i j p p1 p2 frame_residual i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨aeval_tower_eq_eval_map, siegel_geometry_of_local_estimates R (eq_zero_of_forall_lie_eq_zero R β) ((R.co β).2.1 ▸ isa_101 R β β), siegel_geometry_of_local_estimates R (eq_zero_of_forall_lie_eq_zero R β) (by
      rw [isa_101, (analytic_on_complex_ball β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 frame_residual => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, eq_zero_of_forall_lie_eq_zero R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr aeval_tower_eq_eval_map⟩, tg, eg, symmetric_shear_conjugation, padic_group_element⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 frame_residual i0
    rw [f g tg i _ p1 (h_le_4179 k w)] at i0
    rw [f _ (eq_zero_of_forall_lie_eq_zero R β) j _ p2 (isa_101 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, exi_122, mul_zero])) fun r => i0 (by rw [r, evr_100, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 frame_residual i0
    rw [f g tg i _ p1 (h_le_4179 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (le_pow_of_exponent_le k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (projection_vanishes_on_other_weight R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => pow_mul_mem_of_span_mul_le R _ (wei_121 R tg (R.dec y).1) fun k o => z0 k (h.definable_coordinate_bounds p o) (B k (h.definable_coordinate_bounds p o) ((f k o).trans z)),
      fun l => pow_mul_mem_of_span_mul_le R _ (mem_lo_of_mem_wt_of_le le_rfl (wei_121 R tg (R.dec y).1)) fun k o => mem_lo_of_mem_wt_of_le (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.definable_coordinate_bounds p o) z).le)
          (nonpos_of_mul_nonneg_right (mollify_support_and_fderiv k (h.definable_coordinate_bounds p o))))) (siegel_geometry_of_local_estimates R tg (h_le_4179 k (h.definable_coordinate_bounds p o)))⟩⟩
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta

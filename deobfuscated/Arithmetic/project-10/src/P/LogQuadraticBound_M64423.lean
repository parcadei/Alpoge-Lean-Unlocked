module

public import P.ExistsFiniteFiberOffExceptionalSet_M27842
import P.EvalMemComplexityFiltration_M64247

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace SaturatedSiegelFamilyData
variable (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M)
theorem eventually_exists_ratio_multiplier_1 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((𝔟.b (e + 1)).map (binary_monomial_row p (e + 1))) = Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e) := by
  rw [MatrixPolynomials.bounded_multiplier_invariant hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (MatrixPolynomials.rotated_pair_ne_zero hp), add_sub_cancel_right]

theorem eval_mem_complexity_filtration_1 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (binary_monomial_row p e) := MatrixPolynomials.eval_mem_complexity_filtration_1 𝔟.sat.mul hp

private theorem map_binary_monomial_row_le (p : K × K) (e : ℕ) : (𝔟.b e).map (binary_monomial_row p e) ≤ 𝔟.exi_113 p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (binary_monomial_row p e)) e

private theorem eventually_bounded_fiber_ratio {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 (Fin_101.eta_100 (𝔟.exi_113 p))) := by
  simp only [← 𝔟.eventually_exists_ratio_multiplier_1 hp]
  exact (CompleteValuedLattice.tendsto_val_isup_of_monotone (L := M.Sub Unit) (𝔟.eval_mem_complexity_filtration_1 hp)).comp (tendsto_add_atTop_nat 1)

private theorem increment_le_of_step_le : Monotone fun e => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.eventually_exists_ratio_multiplier_1 (one_point_factor_ne_zero OnePoint.infty)]
  exact Fin_101.ratio_multiplier_mono (𝔟.eval_mem_complexity_filtration_1 (one_point_factor_ne_zero _) (Nat.succ_le_succ h))

theorem tendsto_ratio_multiplier : Tendsto (fun e => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 𝔟.exi_111) :=
  tendsto_atTop_ciSup 𝔟.increment_le_of_step_le
    ⟨_, Set.forall_mem_range.2 (𝔟.increment_le_of_step_le.ge_of_tendsto (𝔟.eventually_bounded_fiber_ratio (one_point_factor_ne_zero OnePoint.infty)))⟩

theorem fiber_rank_eq {p : K × K} (hp : p ≠ 0) : Fin_101.eta_100 (𝔟.exi_113 p) = 𝔟.exi_111 :=
  tendsto_nhds_unique (𝔟.eventually_bounded_fiber_ratio hp) 𝔟.tendsto_ratio_multiplier

theorem polynomial_criterion_smul (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.exi_113 (c • p) = 𝔟.exi_113 p :=
  iSup_congr fun e => by rw [MatrixPolynomials.binary_monomial_row_smul, int_102.Sub.map_unit_smul (pow_ne_zero _ hc).isUnit]

theorem fiber_bound_mono {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) (p : K × K) : 𝔟.exi_113 p ≤ h_loc_9128.exi_113 p :=
  iSup_mono fun e => int_102.Sub.map_monomial_1 _ (le_iff_pointwise.1 h e)

theorem rank_difference_bound : Monotone fun e : ℕ => e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.increment_le_of_step_le.ge_of_tendsto 𝔟.tendsto_ratio_multiplier e
    push_cast
    linarith

private theorem multiplier_le_cubic (e : ℕ) : Fin_101.eta_100 (𝔟.b e) ≤ e * 𝔟.exi_111 := by
  simpa [MatrixPolynomials.subspace_weight_empty_eq_zero] using 𝔟.rank_difference_bound e.zero_le

theorem algebraic_independence_coefficient_bound_nonneg : 0 ≤ 𝔟.coefficient_bound_of_algebraic_independence := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.multiplier_le_cubic e)

theorem polynomial_measure_principle.tendsto_of_controlled_product {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    Tendsto (fun e : ℕ => e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 𝔟.coefficient_bound_of_algebraic_independence) := tendsto_atTop_ciSup 𝔟.rank_difference_bound h

private theorem polynomial_measure_principle.relative_adjoin_bound {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (e : ℕ) : e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) ≤ 𝔟.coefficient_bound_of_algebraic_independence := le_ciSup h e

private theorem polynomial_measure_and_coefficient_bound {𝔟 : SaturatedSiegelFamilyData M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) ≤ C) :
    𝔟.polynomial_measure_principle ∧ 𝔟.coefficient_bound_of_algebraic_independence ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem growth_rate_eq_of_linear_bound {𝔟 : SaturatedSiegelFamilyData M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ Fin_101.eta_100 (𝔟.b e))
    (high : ∀ e : ℕ, Fin_101.eta_100 (𝔟.b e) ≤ e * ρ) : 𝔟.exi_111 = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 𝔟.exi_111) := by
    simpa only [Finset.sum_range_sub fun e => Fin_101.eta_100 (𝔟.b e), MatrixPolynomials.subspace_weight_empty_eq_zero, sub_zero] using 𝔟.tendsto_ratio_multiplier.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have lie_bracket_eq_zero_of_ne : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ lie_bracket_eq_zero_of_ne, mul_sub, mul_inv_cancel_left₀ lie_bracket_eq_zero_of_ne.ne']
    exact low e
  · exact (inv_mul_le_iff₀ lie_bracket_eq_zero_of_ne).2 (high e)

theorem const_fiber (S : M.Sub Unit) (p : K × K) : (const S).exi_113 p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => MatrixPolynomials.weighted_tensor_sum_integral S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).map_binary_monomial_row_le p 1).trans_eq' ?_)
  · rw [hb]
    exact (int_102.Sub.map_pow_le_pow_1 _ S).trans_eq (int_102.Sub.pow_unit_1 S)
  · rw [hb, int_102.Sub.map_id_pow (s := Matrix.of fun _ _ => 1), int_102.Sub.pow_unit_1]
    ext
    simp [Matrix.mul_apply, binary_monomial_row]

theorem const_rank_eq (S : M.Sub Unit) : (const S).exi_111 = Fin_101.eta_100 S := by
  rw [← (const S).fiber_rank_eq (one_point_factor_ne_zero OnePoint.infty), const_fiber]

theorem const_condition_and_bound (S : M.Sub Unit) : (const S).polynomial_measure_principle ∧ (const S).coefficient_bound_of_algebraic_independence = 0 := by
  have h := polynomial_measure_and_coefficient_bound (𝔟 := const S) (C := 0) fun e => by
    rw [const_rank_eq, show (const S).b e = deriv_eq_sum_of_weighted_sum fun _ => S from rfl, rank_direct_sum_eq_sum]
    simp
  exact ⟨h.1, h.2.antisymm (algebraic_independence_coefficient_bound_nonneg _)⟩

theorem const_top_apply (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := product_top_eq_top
theorem const_bot_apply (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := submodule_sum_bot

section
variable [Infinite K] {𝔟 h_loc_9128}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem bounded_ratio_of_satisfying_model (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) (e : ℕ) : Fin_101.eta_100 (M := M) (𝔟.b e ⊔ h_loc_9128.b e) =
    Fin_101.eta_100 (𝔟.b e) + Fin_101.eta_100 (h_loc_9128.b e) - Fin_101.eta_100 ((𝔟.log_quadratic_bound h_loc_9128).b e) :=
  eq_sub_of_add_eq (Fin_101.weight_sup_add_weight_inf _ _)

omit [Infinite K] in
private theorem rank_measure_of_nonzero_pair (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((𝔟.b e ⊔ h_loc_9128.b e).map (binary_monomial_row p e)) ≤ 𝔟.exi_111 + h_loc_9128.exi_111 - Fin_101.eta_100 (M := M) (𝔟.exi_113 p ⊓ h_loc_9128.exi_113 p) := by
  rw [← 𝔟.fiber_rank_eq hp, ← h_loc_9128.fiber_rank_eq hp, ← Fin_101.weight_sup_add_weight_inf, add_sub_cancel_right, int_102.Sub.subspace_correspondence_map_sup]
  exact Fin_101.ratio_multiplier_mono (sup_le_sup (𝔟.map_binary_monomial_row_le p e) (h_loc_9128.map_binary_monomial_row_le p e))

theorem paired_model_measure_bound (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.log_quadratic_bound h_loc_9128).exi_111 ≤ Fin_101.eta_100 (M := M) (𝔟.exi_113 p ⊓ h_loc_9128.exi_113 p) := by
  rw [← fiber_rank_eq _ hp]
  exact Fin_101.ratio_multiplier_mono (le_inf (fiber_bound_mono (le_iff_pointwise.2 fun _ => inf_le_left) p) (fiber_bound_mono (le_iff_pointwise.2 fun _ => inf_le_right) p))

private theorem rank_measure_of_projective_point (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) (s : OnePoint K) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((𝔟.b e ⊔ h_loc_9128.b e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ 𝔟.exi_111 + h_loc_9128.exi_111 - (𝔟.log_quadratic_bound h_loc_9128).exi_111 :=
  (rank_measure_of_nonzero_pair 𝔟 h_loc_9128 (one_point_factor_ne_zero s) e).trans (sub_le_sub_left (paired_model_measure_bound 𝔟 h_loc_9128 (one_point_factor_ne_zero s)) _)

theorem polynomial_measure_principle.log_quadratic_bound (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) : (𝔟.log_quadratic_bound h_loc_9128).polynomial_measure_principle :=
  (polynomial_measure_and_coefficient_bound (C := 𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence) fun e => by
    have := MatrixPolynomials.rank_bound_of_cofinite_evaluations (.of_forall fun s => rank_measure_of_projective_point 𝔟 h_loc_9128 s e)
    rw [bounded_ratio_of_satisfying_model] at this
    linarith [h.relative_adjoin_bound e, h'.relative_adjoin_bound e]).1

theorem gen_mem_filtration {a : Inv_100 M} (h : a.divisor_degree_bound) (ρ C : ℝ) (exi_115 : ∀ s e, Fin_101.eta_100 (M := M) ((a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ Fin_101.eta_100 (a e)) :
    (gen a h).polynomial_measure_principle ∧ (gen a h).exi_111 = ρ ∧ (gen a h).coefficient_bound_of_algebraic_independence ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => Fin_101.eta_100 (M := M) (⨆ e, (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ Fin_101.eta_100 ((gen a h).b e) := fun e => (hlg e).trans (Fin_101.ratio_multiplier_mono (MatrixPolynomials.le_transform_siegel_family a e))
  have hrk : (gen a h).exi_111 = ρ := growth_rate_eq_of_linear_bound low (MatrixPolynomials.siegel_family_linear_bound h exi_115)
  have con_105 := polynomial_measure_and_coefficient_bound (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨con_105.1, hrk, con_105.2, MatrixPolynomials.le_transform_siegel_family a, MatrixPolynomials.siegel_family_affine_bound h exi_115 hlg⟩

private theorem log_quadratic_minor_difference_bound (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    (𝔟.polynomial_matrix_induction_step h_loc_9128).polynomial_measure_principle ∧ (𝔟.polynomial_matrix_induction_step h_loc_9128).exi_111 = 𝔟.exi_111 + h_loc_9128.exi_111 - (𝔟.log_quadratic_bound h_loc_9128).exi_111 :=
  (gen_mem_filtration (𝔟.sat.mul.ana_100 h_loc_9128.sat.mul) _ (𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence) (rank_measure_of_projective_point 𝔟 h_loc_9128) fun e => by
    rw [bounded_ratio_of_satisfying_model]
    linarith [h.relative_adjoin_bound e, h'.relative_adjoin_bound e, (𝔟.log_quadratic_bound h_loc_9128).multiplier_le_cubic e]).imp_right And.left

theorem polynomial_measure_principle.polynomial_matrix_induction_step (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) : (𝔟.polynomial_matrix_induction_step h_loc_9128).polynomial_measure_principle := (log_quadratic_minor_difference_bound h h').1
theorem minor_rank_add (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) : (𝔟.polynomial_matrix_induction_step h_loc_9128).exi_111 + (𝔟.log_quadratic_bound h_loc_9128).exi_111 = 𝔟.exi_111 + h_loc_9128.exi_111 :=
  eq_sub_iff_add_eq.1 (log_quadratic_minor_difference_bound h h').2
theorem le_induction_step : 𝔟 ≤ 𝔟.polynomial_matrix_induction_step h_loc_9128 :=
  le_iff_pointwise.2 fun e => le_sup_left.trans (MatrixPolynomials.le_transform_siegel_family (fun e => 𝔟.b e ⊔ h_loc_9128.b e) e)
theorem right_le_polynomial_step : h_loc_9128 ≤ 𝔟.polynomial_matrix_induction_step h_loc_9128 :=
  le_iff_pointwise.2 fun e => le_sup_right.trans (MatrixPolynomials.le_transform_siegel_family (fun e => 𝔟.b e ⊔ h_loc_9128.b e) e)

theorem drop (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) (T : Finset (OnePoint K)) :
    (𝔟.polynomial_matrix_induction_step h_loc_9128).coefficient_bound_of_algebraic_independence + (𝔟.log_quadratic_bound h_loc_9128).coefficient_bound_of_algebraic_independence + ∑ s ∈ T, (Fin_101.eta_100 (M := M) (𝔟.exi_113 (field_range_le_of_ratios_generate s) ⊓ h_loc_9128.exi_113 (field_range_le_of_ratios_generate s)) - (𝔟.log_quadratic_bound h_loc_9128).exi_111)
      ≤ 𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence := by
  obtain ⟨q, hq, polynomial_growth_and_local_extension⟩ := MatrixPolynomials.coeff_mem_of_eval_mem (M := M) T
  refine le_of_tendsto' (((h.polynomial_matrix_induction_step h').tendsto_of_controlled_product.add
    ((h.log_quadratic_bound h').tendsto_of_controlled_product.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := polynomial_growth_and_local_extension e _ rfl (𝔟.b (e + T.card) ⊔ h_loc_9128.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => rank_measure_of_nonzero_pair 𝔟 h_loc_9128 (one_point_factor_ne_zero s) (e + T.card)
  have h₃ : Fin_101.eta_100 (M := M) ((𝔟.b (e + T.card) ⊔ h_loc_9128.b (e + T.card)).exi_108 (rectangular_polynomial_matrix q e (e + T.card))) ≤
      Fin_101.eta_100 ((𝔟.polynomial_matrix_induction_step h_loc_9128).b e) := Fin_101.ratio_multiplier_mono (MatrixPolynomials.coefficient_matrix_bound (a := fun e => 𝔟.b e ⊔ h_loc_9128.b e) hq rfl)
  have h₄ := h.relative_adjoin_bound (e + T.card)
  have h₅ := h'.relative_adjoin_bound (e + T.card)
  rw [bounded_ratio_of_satisfying_model] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (log_quadratic_minor_difference_bound h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_inf_1 (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    Tendsto (fun s : OnePoint K => Fin_101.eta_100 (M := M) (𝔟.exi_113 (field_range_le_of_ratios_generate s) ⊓ h_loc_9128.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 (𝔟.log_quadratic_bound h_loc_9128).exi_111) := by
  have := MatrixPolynomials.tendsto_zero_of_bounded_finite_sums (c := 𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence) (fun s => sub_nonneg.2 (paired_model_measure_bound 𝔟 h_loc_9128 (one_point_factor_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.polynomial_matrix_induction_step h_loc_9128).algebraic_independence_coefficient_bound_nonneg, (𝔟.log_quadratic_bound h_loc_9128).algebraic_independence_coefficient_bound_nonneg]
  simpa using this.add_const (𝔟.log_quadratic_bound h_loc_9128).exi_111
end

theorem controlled_indicator_product_1 [Infinite K] {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (h : 𝔟.polynomial_measure_principle) :
    (𝔟.siegel_value_le_of_polynomial_map d).polynomial_measure_principle ∧ (𝔟.siegel_value_le_of_polynomial_map d).exi_111 = 𝔟.exi_111 ∧ (𝔟.siegel_value_le_of_polynomial_map d).coefficient_bound_of_algebraic_independence ≤ 𝔟.coefficient_bound_of_algebraic_independence ∧
      Tendsto (fun s => Con_101.is_term_conditional_prod ((𝔟.siegel_value_le_of_polynomial_map d).exi_113 (field_range_le_of_ratios_generate s)) (d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s)))) cofinite (𝓝 0) := by
  have exi_115 : ∀ s e, (d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e)).map (binary_monomial_row (field_range_le_of_ratios_generate s) e) ≤ d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s)) := fun s e =>
    (d.map_le _ _).trans ((d.transfer_invariant_valuation_predicate Unit).monotone (𝔟.map_binary_monomial_row_le _ e))
  have hgr : ∀ s, Fin_101.eta_100 (d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s))) = 𝔟.exi_111 := fun s => by rw [d.rank_transport_eq, 𝔟.fiber_rank_eq (one_point_factor_ne_zero s)]
  obtain ⟨fin, hrk, con_105, le, lim⟩ := gen_mem_filtration (𝔟.sat.mul.siegel_value_le_of_polynomial_map d) 𝔟.exi_111 𝔟.coefficient_bound_of_algebraic_independence
    (fun s e => (Fin_101.ratio_multiplier_mono (exi_115 s e)).trans_eq (hgr s)) fun e => by rw [d.rank_transport_eq]; linarith [h.relative_adjoin_bound e]
  refine ⟨fin, hrk, con_105, squeeze_zero (fun s => Con_101.controlled_product_nonneg_1 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.exi_111).const_mul 2)⟩
  have h₁ := Fin_101.weight_sup_add_weight_inf ((𝔟.siegel_value_le_of_polynomial_map d).exi_113 (field_range_le_of_ratios_generate s)) (d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s)))
  have h₂ : Fin_101.eta_100 (M := N) (⨆ e, (d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e)).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤
      Fin_101.eta_100 (M := N) ((𝔟.siegel_value_le_of_polynomial_map d).exi_113 (field_range_le_of_ratios_generate s) ⊓ d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s))) :=
    Fin_101.ratio_multiplier_mono (le_inf (iSup_mono fun e => int_102.Sub.map_monomial_1 _ (le e)) (iSup_le (exi_115 s)))
  rw [hgr, fiber_rank_eq _ (one_point_factor_ne_zero s), show (𝔟.siegel_value_le_of_polynomial_map d).exi_111 = 𝔟.exi_111 from hrk] at h₁
  simp only [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier]
  linarith
end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102

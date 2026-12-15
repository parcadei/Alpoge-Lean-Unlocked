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
private theorem exists_adjoint_update {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : Fin_101.eta_100 A ≤ Fin_101.eta_100 B :=
  Fin_101.subspace_measure_strict_mono.monotone h
private theorem map_binary_monomial_row_le (p : K × K) (e : ℕ) : (𝔟.b e).map (binary_monomial_row p e) ≤ 𝔟.exi_113 p :=
  le_iSup (fun e => (𝔟.b e).map (binary_monomial_row p e)) e
theorem eventually_exists_ratio_multiplier_1 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((𝔟.b (e + 1)).map (binary_monomial_row p (e + 1))) = Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e) := by
  have h := MatrixPolynomials.bounded_multiplier_invariant (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (MatrixPolynomials.rotated_pair_ne_zero hp)] at h
  linarith
theorem eval_mem_complexity_filtration_1 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (binary_monomial_row p e) :=
  MatrixPolynomials.eval_mem_complexity_filtration_1 𝔟.sat.mul hp
private theorem one_zero_pair_ne_zero : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem increment_le_of_step_le : Monotone fun e => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.eventually_exists_ratio_multiplier_1 one_zero_pair_ne_zero]
  exact exists_adjoint_update (𝔟.eval_mem_complexity_filtration_1 one_zero_pair_ne_zero (by omega : i + 1 ≤ j + 1))
private theorem filtration_rank_increment : BddAbove (Set.range fun e => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e)) :=
  ⟨Fin_101.eta_100 (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.eventually_exists_ratio_multiplier_1 one_zero_pair_ne_zero e).ge.trans (exists_adjoint_update le_top)⟩
theorem tendsto_ratio_multiplier : Tendsto (fun e => Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 𝔟.exi_111) :=
  tendsto_atTop_ciSup 𝔟.increment_le_of_step_le 𝔟.filtration_rank_increment
private theorem rank_measure_le_minor_bound (e : ℕ) : Fin_101.eta_100 (𝔟.b (e + 1)) - Fin_101.eta_100 (𝔟.b e) ≤ 𝔟.exi_111 := le_ciSup 𝔟.filtration_rank_increment e
theorem fiber_rank_eq {p : K × K} (hp : p ≠ 0) : Fin_101.eta_100 (𝔟.exi_113 p) = 𝔟.exi_111 :=
  tendsto_nhds_unique (((CompleteValuedLattice.tendsto_val_isup_of_monotone (𝔟.eval_mem_complexity_filtration_1 hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.eventually_exists_ratio_multiplier_1 hp e) 𝔟.tendsto_ratio_multiplier
private theorem fiber_bound_smul_le (p : K × K) (c : K) : 𝔟.exi_113 (c • p) ≤ 𝔟.exi_113 p := iSup_mono fun e => by
  rw [MatrixPolynomials.binary_monomial_row_smul]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [matrix_action_smul]
  exact Submodule.smul_mem _ _ (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩)
theorem polynomial_criterion_smul (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.exi_113 (c • p) = 𝔟.exi_113 p :=
  le_antisymm (𝔟.fiber_bound_smul_le p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.fiber_bound_smul_le (c • p) c⁻¹)
theorem fiber_bound_mono {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) (p : K × K) : 𝔟.exi_113 p ≤ h_loc_9128.exi_113 p :=
  iSup_mono fun e => int_102.Sub.map_monomial_1 _ (le_iff_pointwise.1 h e)
theorem rank_difference_bound : Monotone fun e : ℕ => e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.rank_measure_le_minor_bound e; push_cast; linarith
private theorem multiplier_le_cubic (e : ℕ) : Fin_101.eta_100 (𝔟.b e) ≤ e * 𝔟.exi_111 := by
  have h := 𝔟.rank_difference_bound (Nat.zero_le e)
  have h0 := MatrixPolynomials.subspace_weight_empty_eq_zero (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem algebraic_independence_coefficient_bound_nonneg : 0 ≤ 𝔟.coefficient_bound_of_algebraic_independence := Real.iSup_nonneg fun e => by linarith [𝔟.multiplier_le_cubic e]
theorem polynomial_measure_principle.tendsto_of_controlled_product {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    Tendsto (fun e : ℕ => e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 𝔟.coefficient_bound_of_algebraic_independence) := tendsto_atTop_ciSup 𝔟.rank_difference_bound h
private theorem polynomial_measure_principle.relative_adjoin_bound {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (e : ℕ) : e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) ≤ 𝔟.coefficient_bound_of_algebraic_independence :=
  le_ciSup h e
private theorem polynomial_measure_and_coefficient_bound {𝔟 : SaturatedSiegelFamilyData M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.exi_111 - Fin_101.eta_100 (𝔟.b e) ≤ C) :
    𝔟.polynomial_measure_principle ∧ 𝔟.coefficient_bound_of_algebraic_independence ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem const_fiber (S : M.Sub Unit) (p : K × K) : (const S).exi_113 p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    rw [show arithmeticAction_1 M.W (binary_monomial_row p e) x = ∑ i, binary_monomial_row p e () i • fun _ : Unit => x i from
      funext fun k => by simp [binary_map_apply_eq_sum, Finset.sum_apply, binary_monomial_row]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_coordinate_product_iff _ x).1 hx i)
  · refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨fun _ => y (), (mem_coordinate_product_iff _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [binary_map_apply_eq_sum, binary_monomial_row]
private theorem const_filtration_rank (S : M.Sub Unit) (e : ℕ) : Fin_101.eta_100 ((const S).b e) = e * Fin_101.eta_100 S := by
  simp [const, rank_direct_sum_eq_sum]
theorem const_rank_eq (S : M.Sub Unit) : (const S).exi_111 = Fin_101.eta_100 S := by
  simp only [exi_111, const_filtration_rank]
  push_cast
  ring_nf
  exact ciSup_const
theorem const_condition_and_bound (S : M.Sub Unit) : (const S).polynomial_measure_principle ∧ (const S).coefficient_bound_of_algebraic_independence = 0 := by
  have h : ∀ e : ℕ, e * (const S).exi_111 - Fin_101.eta_100 ((const S).b e) = 0 := fun e =>
      by rw [const_rank_eq, const_filtration_rank]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [coefficient_bound_of_algebraic_independence, h, ciSup_const]
theorem const_top_apply (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := product_top_eq_top
theorem const_bot_apply (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := submodule_sum_bot
private theorem nonpos_of_nat_mul_bounded {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem growth_rate_eq_of_linear_bound {𝔟 : SaturatedSiegelFamilyData M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ Fin_101.eta_100 (𝔟.b e))
    (high : ∀ e : ℕ, Fin_101.eta_100 (𝔟.b e) ≤ e * ρ) : 𝔟.exi_111 = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (Fin_101.eta_100 (𝔟.b (n + 1)) - Fin_101.eta_100 (𝔟.b n)) ≤ Fin_101.eta_100 (𝔟.b (n + k)) -
        Fin_101.eta_100 (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.increment_le_of_step_le (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (nonpos_of_nat_mul_bounded (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (nonpos_of_nat_mul_bounded (C := C) fun k => ?_)
    have := low k
    have := 𝔟.multiplier_le_cubic k
    linarith

section
variable [Infinite K] {𝔟 h_loc_9128}
set_option linter.unusedSectionVars false
theorem paired_model_measure_bound (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.log_quadratic_bound h_loc_9128).exi_111 ≤ Fin_101.eta_100 (M := M) (𝔟.exi_113 p ⊓ h_loc_9128.exi_113 p) := by
  rw [← fiber_rank_eq _ hp]
  exact exists_adjoint_update (le_inf (fiber_bound_mono (le_iff_pointwise.2 fun _ => inf_le_left) p)
      (fiber_bound_mono (le_iff_pointwise.2 fun _ => inf_le_right) p))
private theorem bounded_ratio_of_satisfying_model (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) (e : ℕ) : Fin_101.eta_100 (M := M) (𝔟.b e ⊔ h_loc_9128.b e) =
    Fin_101.eta_100 (𝔟.b e) + Fin_101.eta_100 (h_loc_9128.b e) - Fin_101.eta_100 ((𝔟.log_quadratic_bound h_loc_9128).b e) := by
  have := Fin_101.weight_sup_add_weight_inf (𝔟.b e) (h_loc_9128.b e)
  change _ = _ - Fin_101.eta_100 (𝔟.b e ⊓ h_loc_9128.b e)
  linarith

private theorem rank_measure_of_nonzero_pair (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((𝔟.b e ⊔ h_loc_9128.b e).map (binary_monomial_row p e)) ≤ 𝔟.exi_111 + h_loc_9128.exi_111 - Fin_101.eta_100 (M := M) (𝔟.exi_113 p ⊓ h_loc_9128.exi_113 p) := by
  have := Fin_101.weight_sup_add_weight_inf (𝔟.exi_113 p) (h_loc_9128.exi_113 p)
  have := exists_adjoint_update (M := M) (sup_le_sup (𝔟.map_binary_monomial_row_le p e) (h_loc_9128.map_binary_monomial_row_le p e))
  rw [int_102.Sub.subspace_correspondence_map_sup]
  rw [fiber_rank_eq _ hp, fiber_rank_eq _ hp] at *
  linarith
private theorem rank_measure_of_projective_point (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) (s : OnePoint K) (e : ℕ) :
    Fin_101.eta_100 (M := M) ((𝔟.b e ⊔ h_loc_9128.b e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ 𝔟.exi_111 + h_loc_9128.exi_111 - (𝔟.log_quadratic_bound h_loc_9128).exi_111 :=
  (rank_measure_of_nonzero_pair 𝔟 h_loc_9128 (one_point_factor_ne_zero s) e).trans (by linarith [paired_model_measure_bound 𝔟 h_loc_9128 (one_point_factor_ne_zero s)])
theorem polynomial_measure_principle.log_quadratic_bound (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) : (𝔟.log_quadratic_bound h_loc_9128).polynomial_measure_principle := by
  refine ⟨𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := MatrixPolynomials.rank_bound_of_cofinite_evaluations (Eventually.of_forall fun s => rank_measure_of_projective_point 𝔟
      h_loc_9128 s e)
  have := bounded_ratio_of_satisfying_model 𝔟 h_loc_9128 e
  have := h.relative_adjoin_bound e
  have := h'.relative_adjoin_bound e
  dsimp only
  linarith

theorem gen_mem_filtration {a : Inv_100 M} (h : a.divisor_degree_bound) (ρ C : ℝ) (exi_115 : ∀ s e, Fin_101.eta_100 (M := M) ((a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ Fin_101.eta_100 (a e)) :
    (gen a h).polynomial_measure_principle ∧ (gen a h).exi_111 = ρ ∧ (gen a h).coefficient_bound_of_algebraic_independence ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => Fin_101.eta_100 (M := M) (⨆ e, (a e).map (binary_monomial_row (field_range_le_of_ratios_generate s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := MatrixPolynomials.le_transform_siegel_family a
  have low : ∀ e : ℕ, e * ρ - C ≤ Fin_101.eta_100 ((gen a h).b e) := fun e => (hlg e).trans (exists_adjoint_update (hle e))
  have hrk := growth_rate_eq_of_linear_bound low (MatrixPolynomials.siegel_family_linear_bound h exi_115)
  obtain ⟨hf, hd⟩ := polynomial_measure_and_coefficient_bound (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, MatrixPolynomials.siegel_family_affine_bound h exi_115 hlg⟩

private theorem log_quadratic_minor_difference_bound (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    (𝔟.polynomial_matrix_induction_step h_loc_9128).polynomial_measure_principle ∧ (𝔟.polynomial_matrix_induction_step h_loc_9128).exi_111 = 𝔟.exi_111 + h_loc_9128.exi_111 - (𝔟.log_quadratic_bound h_loc_9128).exi_111 := by
  obtain ⟨hf, hr, -⟩ := gen_mem_filtration (𝔟.sat.mul.ana_100 h_loc_9128.sat.mul) _ (𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence)
      (rank_measure_of_projective_point 𝔟 h_loc_9128) fun e => by
    have := bounded_ratio_of_satisfying_model 𝔟 h_loc_9128 e
    have := h.relative_adjoin_bound e
    have := h'.relative_adjoin_bound e
    have := (𝔟.log_quadratic_bound h_loc_9128).multiplier_le_cubic e
    linarith
  exact ⟨hf, hr⟩
theorem polynomial_measure_principle.polynomial_matrix_induction_step (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) : (𝔟.polynomial_matrix_induction_step h_loc_9128).polynomial_measure_principle := (log_quadratic_minor_difference_bound h h').1
theorem minor_rank_add (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) : (𝔟.polynomial_matrix_induction_step h_loc_9128).exi_111 + (𝔟.log_quadratic_bound h_loc_9128).exi_111 = 𝔟.exi_111 + h_loc_9128.exi_111 := by
  linarith [(log_quadratic_minor_difference_bound h h').2]
theorem le_induction_step : 𝔟 ≤ 𝔟.polynomial_matrix_induction_step h_loc_9128 :=
  le_iff_pointwise.2 fun e => le_sup_left.trans (MatrixPolynomials.le_transform_siegel_family (fun e => 𝔟.b e ⊔ h_loc_9128.b e) e)
theorem right_le_polynomial_step : h_loc_9128 ≤ 𝔟.polynomial_matrix_induction_step h_loc_9128 :=
  le_iff_pointwise.2 fun e => le_sup_right.trans (MatrixPolynomials.le_transform_siegel_family (fun e => 𝔟.b e ⊔ h_loc_9128.b e) e)

theorem drop (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) (T : Finset (OnePoint K)) :
    (𝔟.polynomial_matrix_induction_step h_loc_9128).coefficient_bound_of_algebraic_independence + (𝔟.log_quadratic_bound h_loc_9128).coefficient_bound_of_algebraic_independence + ∑ s ∈ T, (Fin_101.eta_100 (M := M) (𝔟.exi_113 (field_range_le_of_ratios_generate s) ⊓ h_loc_9128.exi_113 (field_range_le_of_ratios_generate s)) - (𝔟.log_quadratic_bound h_loc_9128).exi_111)
      ≤ 𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence := by
  obtain ⟨q, hq, hL⟩ := MatrixPolynomials.coeff_mem_of_eval_mem (M := M) T
  have blo_104 := log_quadratic_minor_difference_bound h h'
  refine le_of_tendsto' ((blo_104.1.tendsto_of_controlled_product.add ((h.log_quadratic_bound h').tendsto_of_controlled_product.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ h_loc_9128.b (e + T.card))
  have h2 : Fin_101.eta_100 ((𝔟.b (e + T.card) ⊔ h_loc_9128.b (e + T.card)).exi_108 (rectangular_polynomial_matrix q e (e + T.card))) ≤
      Fin_101.eta_100 ((𝔟.polynomial_matrix_induction_step h_loc_9128).b e) :=
    exists_adjoint_update (MatrixPolynomials.coefficient_matrix_bound (a := fun e => 𝔟.b e ⊔ h_loc_9128.b e) (e := e)
            (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => rank_measure_of_nonzero_pair 𝔟 h_loc_9128 (one_point_factor_ne_zero s) (e + T.card)
  have := bounded_ratio_of_satisfying_model 𝔟 h_loc_9128 (e + T.card)
  have := h.relative_adjoin_bound (e + T.card)
  have := h'.relative_adjoin_bound (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [blo_104.2]
  push_cast at *
  linarith
theorem tendsto_inf_1 (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    Tendsto (fun s : OnePoint K => Fin_101.eta_100 (M := M) (𝔟.exi_113 (field_range_le_of_ratios_generate s) ⊓ h_loc_9128.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 (𝔟.log_quadratic_bound h_loc_9128).exi_111) := by
  have := MatrixPolynomials.tendsto_zero_of_bounded_finite_sums (c := 𝔟.coefficient_bound_of_algebraic_independence + h_loc_9128.coefficient_bound_of_algebraic_independence)
      (fun s => sub_nonneg.2 (paired_model_measure_bound 𝔟 h_loc_9128 (one_point_factor_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.polynomial_matrix_induction_step h_loc_9128).algebraic_independence_coefficient_bound_nonneg, (𝔟.log_quadratic_bound h_loc_9128).algebraic_independence_coefficient_bound_nonneg]
  simpa using this.add_const (𝔟.log_quadratic_bound h_loc_9128).exi_111
end

theorem controlled_indicator_product_1 [Infinite K] {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (h : 𝔟.polynomial_measure_principle) :
    (𝔟.siegel_value_le_of_polynomial_map d).polynomial_measure_principle ∧ (𝔟.siegel_value_le_of_polynomial_map d).exi_111 = 𝔟.exi_111 ∧ (𝔟.siegel_value_le_of_polynomial_map d).coefficient_bound_of_algebraic_independence ≤ 𝔟.coefficient_bound_of_algebraic_independence ∧
      Tendsto (fun s => Con_101.is_term_conditional_prod ((𝔟.siegel_value_le_of_polynomial_map d).exi_113 (field_range_le_of_ratios_generate s)) (d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s)))) cofinite (𝓝 0) := by
  have transfer_bound_of_fiber_sums : ∀ s e, ((d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e)).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤ d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s)) :=
    fun s e => (d.map_le _ _).trans ((d.transfer_invariant_valuation_predicate Unit).mono (𝔟.map_binary_monomial_row_le _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := gen_mem_filtration (𝔟.sat.mul.siegel_value_le_of_polynomial_map d) 𝔟.exi_111 𝔟.coefficient_bound_of_algebraic_independence
    (fun s e => (exists_adjoint_update (transfer_bound_of_fiber_sums s e)).trans_eq (by rw [d.rank_transport_eq, fiber_rank_eq _ (one_point_factor_ne_zero s)]))
    fun e => by have := h.relative_adjoin_bound e; have := d.rank_transport_eq (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => Con_101.controlled_product_nonneg_1 _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.exi_111).const_mul 2)⟩
  have := Fin_101.weight_sup_add_weight_inf ((𝔟.siegel_value_le_of_polynomial_map d).exi_113 (field_range_le_of_ratios_generate s)) (d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s)))
  have : Fin_101.eta_100 (⨆ e, (d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e)).map (binary_monomial_row (field_range_le_of_ratios_generate s) e)) ≤
      Fin_101.eta_100 ((𝔟.siegel_value_le_of_polynomial_map d).exi_113 (field_range_le_of_ratios_generate s) ⊓ d.transfer_invariant_valuation_predicate Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s))) :=
    exists_adjoint_update (le_inf (iSup_mono fun e => int_102.Sub.map_monomial_1 _ (hle e)) (iSup_le (transfer_bound_of_fiber_sums s)))
  have hr' : (𝔟.siegel_value_le_of_polynomial_map d).exi_111 = 𝔟.exi_111 := hr
  have := (𝔟.siegel_value_le_of_polynomial_map d).fiber_rank_eq (one_point_factor_ne_zero s)
  have := d.rank_transport_eq Unit (𝔟.exi_113 (field_range_le_of_ratios_generate s))
  simp only [Con_101.is_term_conditional_prod, Fin_101.val_eq_ratio_multiplier]
  rw [𝔟.fiber_rank_eq (one_point_factor_ne_zero s)] at *
  linarith
end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102

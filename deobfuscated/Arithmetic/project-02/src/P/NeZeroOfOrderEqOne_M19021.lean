import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace RatFinset

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem expansion_coeff_eq_zero_of_lt (P : Place_1 k F) (z : F) {i : ℤ} {f : F} (h : i < P.valuation_pow_degree_le_of_total_degree_le f) : P.exists_nonzero_coeff_expansion z i f = 0 := by
  unfold Place_1.exists_nonzero_coeff_expansion; rw [if_pos h]

theorem expansion_coeff_eq_1 (P : Place_1 k F) (z f : F) (i : ℤ) : (P.exists_dual_tangent_expansion z f).coeff i = P.exists_nonzero_coeff_expansion z i f := by
  have hb : BddBelow (Function.support fun i => P.exists_nonzero_coeff_expansion z i f) := by
    refine ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun l hl => ?_⟩
    by_contra h
    exact hl (expansion_coeff_eq_zero_of_lt P z (lt_of_not_ge h))
  unfold Place_1.exists_dual_tangent_expansion
  rw [dif_pos hb.isWF.isPWO]

theorem ne_zero_of_order_eq_one (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.valuation_eq_exp_neg_order] at hz; exact absurd hz (by norm_num)

end RatFinset

open RatFinset in
theorem integral_matrix_condition_holds_1 : integral_matrix_condition_31 := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.intermediate_field_polynomial_condition_holds_6; have hA := hC.to_add_valuation_1; have hK := hC.field_algebra_condition; have hV := hC.field_extension_condition_31
  obtain ⟨φ, hφ, h_loc_21117⟩ := hC.extension_algebra_condition_1 k F P z hz
  have hc : ∀ i f, P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := fun i f => by rw [hφ, expansion_coeff_eq_1]
  have z0 := ne_zero_of_order_eq_one P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.exists_nonzero_coeff_expansion z i (c • f) = c * P.exists_nonzero_coeff_expansion z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have curve_point_vanishing_of_fiber_hypotheses : ∀ (i j : ℤ) f, P.exists_nonzero_coeff_expansion z i (z ^ j * f) = P.exists_nonzero_coeff_expansion z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, h_loc_21117, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have integer_ring_criterion_of_saturation : ∀ i c, P.exists_nonzero_coeff_expansion z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have curve_point_bound_of_auxiliary_bounds : ∀ i f, P.finrank_le_sum_local_contributions i f ↔ ∀ l < i, P.exists_nonzero_coeff_expansion z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.local_contribution_bound_zero, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.filtration_iff_le_valuation hf]
      obtain ⟨h1, h2⟩ := hC.field_algebra_condition_21 k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have polynomial_reduction_of_finite_count : ∀ f, P.finrank_le_sum_local_contributions 0 f → P.val f = P.exists_nonzero_coeff_expansion z 0 f := by
    intro f hf
    have h1 := P.sub_residue_mem_next hV hf
    have hg : P.finrank_le_sum_local_contributions 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.finrank_le_sum_local_contributions (-1) z⁻¹ := Or.inr (by rw [P.valuation_exponent_inv_3 hM z0, hz])
      simpa using P.place_bound_const_mul hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.finite_field_data_2 k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, ?_, polynomial_reduction_of_finite_count, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.canonical_order_of_uniformizer hK hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz).1
    let a : Derivation ℤ F F := exists_finite_valuation_test X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, exists_finite_valuation_test]
    have h := (hC.field_finset_condition k F P z a 0 hz ha).2 f i
    have h_loc_21498 : a z = 1 := by simp [a, exists_finite_valuation_test, hD]
    have haf : a f = X.D f / X.D z := by simp [a, exists_finite_valuation_test, div_eq_inv_mul]
    rw [haf, h_loc_21498, P.neighborhood_condition_prod hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have h_loc_5281 : ∀ j : ℤ, P.exists_nonzero_coeff_expansion z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using integer_ring_criterion_of_saturation j 1
    simp only [h_loc_5281, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [expansion_coeff_eq_zero_of_lt P z (show i + 1 < P.valuation_pow_degree_le_of_total_degree_le f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.finrank_le_sum_local_contributions (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.valuation_exponent_zpow_1 hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.exists_nonzero_coeff_expansion z m h = P.exists_nonzero_coeff_expansion z 0 (z ^ (-m) * h) := fun m h => by
      rw [curve_point_vanishing_of_fiber_hypotheses]; ring_nf
    have hf' : P.finrank_le_sum_local_contributions 0 (z ^ (-i) * f) := by simpa using P.place_bound_const_mul hM (hzi i) hf
    have hg' : P.finrank_le_sum_local_contributions 0 (z ^ (-j) * g) := by simpa using P.place_bound_const_mul hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← polynomial_reduction_of_finite_count _ hf', ← polynomial_reduction_of_finite_count _ hg', ← polynomial_reduction_of_finite_count _ (by simpa using P.place_bound_const_mul hM hf' hg'),
      P.residue_congr_mul hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.canonical_order_of_uniformizer hK hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
    by_cases hq : q = 0
    · subst hq; simp [P.local_contribution_bound_zero]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.filtration_iff_le_valuation hq, P.filtration_iff_le_valuation hq', P.ord_div hM hq (zpow_ne_zero _ hD), P.valuation_exponent_zpow_1 hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.residue_independent_of_uniformizer k F X P P.exists_bounded_homogeneous_reduction z f (P.rec_101 hC.algebraic_extension_condition_3) hz

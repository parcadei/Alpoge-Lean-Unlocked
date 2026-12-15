module

public import P.CubicSplittingHeightData_M17872
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ExistsRatOfHeightBound_M64312
public import P.NormKroneckerEqMul_M72247

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem witt_bound_of_cartier_image {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R D o : ℝ} (h : cartier_image_condition y R D o) :
    wit_102 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem up_injective_1 {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem entropy_place_label_le {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} (v : ℤ) {X : characteristic_locus → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.box_place_label v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.box_place_label v (X o)) := Loc.comp hX (e.box_place_label v)
  have h1 := com_125.entropy_le_log_card_of_loc hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (up_injective_1 e)
  have exc_100 : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have hlo_200 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc exc_100 hlo_200 (Nat.cast_nonneg _)
  linarith

theorem integer_shift_box_bound {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : Inv_100 w (Box q)} {R D o z S S₁ hle_112 : ℝ}
    (v : ℤ) (hr : FiniteIndexData.SeparatedScaleBounds S S₁ hle_112) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : cartier_image_condition y R D o) :
    cartier_image_condition (e.int_100 v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * hle_112) := by
  have h_loc_102 : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := h_loc_102 ▸ hr.power_lower_bound
  have hS : (100 : ℝ) ≤ S := hr.bound_refl
  have h_loc_20382 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have coefficient_norm_4 : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := cartier_image_reindex (e.prime_system_estimate v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have h_le_5616 : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : characteristic_locus → Box q, (e.int_100 v y).Y X = (exi_108 (e.finite_polynomial_system_estimate v) (e.prime_system_estimate v) y).Y X := by
      intro X
      have hconst : (fun o => e.box_place_label v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (exi_108 (e.finite_polynomial_system_estimate v) (e.prime_system_estimate v) y).Y X ⊞₂
          (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.box_place_label v (X o)) = _
      rw [hconst, valuation_matrix_const, Ari_102.MetricCone.smul_zero_1, Ari_102.MetricCone.box_zero_eq_top]
    have h0 : cartier_image_condition (e.int_100 v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine cartier_image_condition_mono h0 ?_ h_le_5616 (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with h_loc_22791
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have h_le_8158 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [h_loc_22791, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt h_le_8158
    have h_loc_5084 : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have h_le_7064 : N ≤ S₁ := by nlinarith
    have hH : ∀ X : characteristic_locus → Box q, siegel_uniformization_1 X → H (fun o => e.box_place_label v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [h_loc_5084]
      exact entropy_place_label_le e v hX.1 hz
    have ha := entropy_bound_of_separated_scales hr 1 (by simp; linarith) (e.box_place_label v) (σ := N) hN1 h_le_7064 hH (by linarith) hD' hc
    have hl : Real.log (N / hle_112) ≤ 2 * Real.log S₁ := by
      have h_le_1119 : 0 < N := by linarith
      have h1 : N / hle_112 ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left h_le_1119.le (by positivity : (0 : ℝ) < 1 / S₁) hr.inv_scale_le
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul h_le_1119.ne' h_loc_20382.ne'] at h2
      have h3 := Real.log_le_log h_le_1119 h_le_7064
      linarith
    refine cartier_image_condition_mono ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have lie_103 : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / hle_112)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem local_residue_scale_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} (v : ℤ) {X : characteristic_locus → Box q} (hX : Loc X)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, filtration_level_condition u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o)) ≤ 1 / sc.T := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have coefficient_norm_4 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hlo_156
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.box_place_label v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates).range).mono (by positivity), ?_⟩
    rw [hconst, valuation_matrix_const, Ari_102.MetricCone.smul_zero_1, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with h_loc_22791
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [h_loc_22791, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have h_loc_5084 : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.box_place_label v (X o)) ≤ N ^ 2 := by
      rw [h_loc_5084]
      simpa using entropy_place_label_le e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.box_place_label v (X o)) := Loc.comp hX (e.box_place_label v)
    obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one h_loc_18580]; exact pol_110) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have h_le_1119 : 0 < N := by linarith
      have h_le_5243 : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (h_loc_5084 ▸ hM)
        rw [Real.log_pow, Real.log_rpow h_loc_18580] at h1
        push_cast at h1
        linarith
      have height_ratio_le : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [height_ratio_le, Real.log_mul h_le_1119.ne' h_loc_18580.ne']
      have h_ne_zero_58 : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [Ari_102.MetricCone.dist_smul_smul]
      simpa using h_loc_14963

theorem residue_cell_family_bound_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, ResidueCellEstimate w sc (q α) (st α)) (hζ : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) (v : ℤ) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    wit_102 (e.int_100 v (Inv_100.wei_100 fun α => (ζ α).toInv_100))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate v (X o) := uniformization_comp_1 (e.prime_system_estimate v) X hX
  have hc : ∀ α, siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate v (X o) α := fun α =>
    ((joint_iff_marginals_and_independence (E := fun α o => e.finite_polynomial_system_estimate v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := local_residue_scale_bound (w := w) e v hX.1 hT hM
  have hU : filtration_level_condition (prime_power_fiber_scaling_finset_sum Finset.univ u) (∑ _α : σ, sc.G) :=
    relation_finset_sum (r := fun x (a : ℝ) => filtration_level_condition x a) (IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have pairwise_disjoint_1 : dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ α).Y fun o => e.finite_polynomial_system_estimate v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (dist_finset_sum_le_sum_dist_1 _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU pairwise_disjoint_1
  refine ⟨Ari_102.MetricCone.box (prime_power_fiber_scaling_finset_sum Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (Ari_102.MetricCone.box (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ α).Y fun o => e.finite_polynomial_system_estimate v (X o) α)
      ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o))) ≤ _
    refine (dist_triangle _ (Ari_102.MetricCone.box (prime_power_fiber_scaling_finset_sum Finset.univ u)
      ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o))) _).trans ?_
    have h1 := Ari_102.number_field_zeta_condition.box_dist_le_right (prime_power_fiber_scaling_finset_sum Finset.univ u) p
      ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o))
    have h2 := Ari_102.number_field_zeta_condition.box_dist_le_right ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => e.box_place_label v (X o))
      (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ α).Y fun o => e.finite_polynomial_system_estimate v (X o) α)
    rw [Ari_102.MetricCone.binary_sum_comm _ (prime_power_fiber_scaling_finset_sum Finset.univ u), Ari_102.MetricCone.binary_sum_comm _ (prime_power_fiber_scaling_finset_sum Finset.univ _)] at h2
    have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) h_loc_18580.le
    linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

module

public import P.RationalBoxApproximation_M51188
public import P.NegMulErrorBound_M48366
public import P.ExistsPolynomialSpecialization_M26371
public import P.EventuallyExpNegLeRpow_M76403
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ScaleEstimateOfCardAndLogBounds_M88786

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem invariant_siegel_family_ext_1 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem endpoint_residue_scale_bound_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : endpoint_order_condition Pl h_arg_11590 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (wed_100 : 0 ≤ v)
    (h_le_85 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (h_monic_37 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (h_le_32 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (st α)) (y : Inv_100 w (Box q)) {d : ℝ}
    (h : Le combine_residue_families_1 (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) y d) :
    Le combine_residue_families_1 (exi_108 (e.finite_polynomial_system_estimate v) (e.prime_system_estimate v) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))
      (e.int_100 v y) (d + prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : Inv_100 w (Box q) := square_corner_bounds_map 1 (e.box_place_label v) exists_bounded_local_ideal_expansion with hP
  set u : Inv_100 w (Box q) := exi_108 (e.finite_polynomial_system_estimate v) (e.prime_system_estimate v) y with hu
  have coefficient_norm_4 : e.int_100 v y = add u P := invariant_siegel_family_ext_1 fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.box_place_label v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => e.box_place_label v (X o)))
    rw [zero_add_left]
  have hL2 : e.int_100 v y = add P u := by
    rw [coefficient_norm_4]
    exact invariant_siegel_family_ext_1 fun X => binary_sum_comm _ _
  have h1 := le_add_right_1 (action_le_reindex (family_le_reindex h (e.finite_polynomial_system_estimate (q := Q₀) v)) (e.prime_system_estimate (q := q) v)) P
  rw [← coefficient_norm_4] at h1
  have h2 := le_add_right_1 (family_le_reindex (ordered_moduli_translation_bound e wed_100 h_le_85 h_monic_37 J) (e.finite_polynomial_system_estimate (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := le_comp_add h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => combine_residue_families_1 p.1 p.2 ≠
      (e.finite_polynomial_system_estimate v).symm (translate_box_1 e v (e.finite_polynomial_system_estimate v ((e.finite_polynomial_system_estimate v).symm
        (combine_residue_families_1 (e.finite_polynomial_system_estimate v p.1) (e.finite_polynomial_system_estimate v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => combine_residue_families_1 p.1 p.2 ≠
        (e.finite_polynomial_system_estimate v).symm (translate_box_1 e v (e.finite_polynomial_system_estimate v ((e.finite_polynomial_system_estimate v).symm
          (combine_residue_families_1 (e.finite_polynomial_system_estimate v p.1) (e.finite_polynomial_system_estimate v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← polynomial_estimate_combine_coordinates e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => combine_residue_families_1 p.1 p.2 ≠
        (e.finite_polynomial_system_estimate v).symm (translate_box_1 e v (e.finite_polynomial_system_estimate v ((e.finite_polynomial_system_estimate v).symm
          (combine_residue_families_1 (e.finite_polynomial_system_estimate v p.1) (e.finite_polynomial_system_estimate v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => card_carry_pairs_le (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have abv_100 := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at abv_100
      exact abv_100.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have h_le_4907 : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have h_le_7359 : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h_monic_37 (e.lo π)
    calc τ' ≤ ∑ h_arg_6281 : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have abv_100 : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_loc_17124
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_le_32 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := analytic_matrix_bounds_map_1 (e.prime_system_estimate (q := Q₀) v) (prime_power_residue_family_condition.scale_estimate_of_card_and_log_bounds hT hσ h_le_32 J le_rfl)
  refine family_le_mono (filtered_pair_density_bound (act' := fun a d => combine_residue_families_1 a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) h_le_4907 hτ1 (by convert hcard) hM) ?_
  exact exists_positive_scale_threshold hT.1 sc.ramification_index_pos.le hT.2.2 sc.tau_pos.le sc.tau_eq_1 hσ h_le_4907 h_le_7359 hS0 hS

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting

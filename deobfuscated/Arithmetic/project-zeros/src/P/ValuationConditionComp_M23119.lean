module
public import P.Eval2PderivSumSmulMap_M00513
public import P.CombineResidueFamilies_M10520
public import P.NegMulErrorBound_M48366
public import P.TransformEqIffRestrictionEq_M82399
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ResidueModulusGrowthBound_M78812
public import P.ExistsResidueCellWithMomentBounds_M18009

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.IndexedResidueSets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section ParameterFamilyControl

def singleton_product_equiv (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : com_125.FlatUltrafilterModel}

theorem le_congr_mono {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {y y' : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_le_5470 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_le_5470).trans hδ

theorem valuation_comp_eq {Γ Δ Δ' : Type} (X : characteristic_locus → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f' (X o)) := by
  unfold witt_lift_matrix_condition
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem valuation_condition_comp {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : characteristic_locus → Γ) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X :=
  valuation_comp_eq X f id fun _ _ => hf.eq_iff

theorem bounded_filtration_map_comp_injective {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : characteristic_locus → Γ)
    (u : w.A.M.F) : filtration_level_condition_bounded_filtration_map (fun o => f (X o)) u = filtration_level_condition_bounded_filtration_map X u := by
  unfold filtration_level_condition_bounded_filtration_map
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Ari_102.PrimeLocalAnalysis.bou_100]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [prime_power_lift_condition_reindex] using this
  · have := congrFun h o
    simp only [prime_power_lift_condition_reindex, Function.comp_apply] at this ⊢
    rw [this]

theorem finset_sum_character_range_zero (u : ℕ → w.A.M.F) : prime_power_fiber_scaling_finset_sum (Finset.range 0) u = 0 := by
  simp [prime_power_fiber_scaling_finset_sum]

theorem coordinate_factor_residue_identity {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : Inv_100 w (σ → ZMod Q')) (X : characteristic_locus → (σ → ZMod Q)) :
    (FiniteIndexData.exi_108 (singleton_product_equiv σ Q) (FiniteIndexData.uniform_fibers_of_equiv (singleton_product_equiv σ Q))
        (complex_period_condition.eval2_pderiv_sum_smul_map (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (FiniteIndexData.exi_108 (singleton_product_equiv σ Q').symm (FiniteIndexData.uniform_fibers_of_equiv (singleton_product_equiv σ Q').symm) y))).Y X =
      (FiniteIndexData.exists_algebraically_closed_lift 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [FiniteIndexData.exi_108, Inv_100.exi_108, complex_period_condition.eval2_pderiv_sum_smul_map, FiniteIndexData.exists_algebraically_closed_lift]
  by_cases hU : ∃ U' : characteristic_locus → (σ → ZMod Q'), siegel_uniformization_1 (exi_114 X U')
  · obtain ⟨U', hU'⟩ := hU
    have double_le_scaled_pow : siegel_uniformization_1 (exi_114 (fun o => singleton_product_equiv σ Q (X o)) (fun o => singleton_product_equiv σ Q' (U' o))) :=
      FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv ((singleton_product_equiv σ Q).prodCongr (singleton_product_equiv σ Q'))) _ hU'
    rw [FiniteIndexData.push_family_apply_1 _ _ _ double_le_scaled_pow, FiniteIndexData.push_family_apply_1 _ _ _ hU', bounded_filtration_map_comp_injective (singleton_product_equiv σ Q).injective]
    congr 1
    dsimp only [complex_period_condition.invariant_siegel_product, complex_period_condition.siegel_family_statistic, FiniteIndexData.product_siegel_family_1, FiniteIndexData.exi_108, Inv_100.exi_108, exi_114]
    rw [finset_sum_character_range_zero, zero_box_add_1, valuation_condition_comp (singleton_product_equiv σ Q').injective U']
    congr 2
    funext o α
    simp [singleton_product_equiv, complex_period_condition.residue_translate, complex_period_condition.fiber_weight_transform, ExtendedRiemannHypothesis_1.Filter.fiber_transform, complex_period_condition.lift, combine_residue_families_1]
  · have double_le_scaled_pow : ¬ ∃ U : characteristic_locus → (σ × Fin 1 → ZMod Q'), siegel_uniformization_1 (exi_114 (fun o => singleton_product_equiv σ Q (X o)) U) := by
      rintro ⟨U, h_loc_369⟩
      exact hU ⟨fun o => (singleton_product_equiv σ Q').symm (U o),
        FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv ((singleton_product_equiv σ Q).prodCongr (singleton_product_equiv σ Q')).symm) _ h_loc_369⟩
    change FiniteIndexData.siegel_family_projection _ (fun o => singleton_product_equiv σ Q (X o)) = FiniteIndexData.siegel_family_projection _ X
    unfold FiniteIndexData.siegel_family_projection
    rw [dif_neg double_le_scaled_pow, dif_neg hU]

theorem ten_le_scale_rpow {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem sqrt_error_absorption {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √s) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) (ten_le_scale_rpow hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have integral_polynomial_hypothesis_of_aux_conditions : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  have eval_zero_combination_eq_sq : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [← Real.rpow_add h_loc_18580]; norm_num
  have e1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add h_loc_18580 _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (ten_le_scale_rpow hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, e1]
  nlinarith


theorem finite_residue_profile_estimate {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (h_loc_969 : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (h_loc_8864 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.InvariantPairApproximation sc Q' (p α))
    (J : ∀ α, w.InvariantPairApproximation sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)
      (complex_period_condition.invariant_siegel_family (w := w) ρ t) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) (ten_le_scale_rpow hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_le_646 : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_le_5968 : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have h_mem_608 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT h_mem_608 (J α)
  choose ζ h_loc_2327 h_arg_9444 using hcell
  have h_loc_419 : (Inv_100.wei_100 fun α => (ζ α).toInv_100) = Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100 := by
    congr 1
    funext α
    exact h_loc_2327 α
  have hN1 := prime_power_residue_family_condition.residue_modulus_growth_bound (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => h_loc_969) (fun _ => h_loc_8864) hT hσ J' h_arg_9444
  rw [h_loc_419] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_loc_18580]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_loc_18580]; norm_num
    have hlo_156 : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := ten_le_scale_rpow hT (by norm_num)
    have analytic_polynomial_condition_of_special_linear : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have h_le_6533 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_loc_8864 h_le_5968 ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_mem_608 h_le_646 ha0
    rw [hsplit]
    push_cast
    nlinarith
  have h_loc_25132 : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := complex_period_condition.invariant_family_shift_bound (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (FiniteIndexData.exi_108 (singleton_product_equiv σ Q').symm (FiniteIndexData.uniform_fibers_of_equiv (singleton_product_equiv σ Q').symm)
      (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq h_loc_25132 hnm
  have hL := FiniteIndexData.family_le_reindex hE (singleton_product_equiv σ Q)
  have hN2 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.exi_108 (singleton_product_equiv σ Q) (FiniteIndexData.uniform_fibers_of_equiv (singleton_product_equiv σ Q))
        (complex_period_condition.eval2_pderiv_sum_smul_map (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (FiniteIndexData.exi_108 (singleton_product_equiv σ Q').symm (FiniteIndexData.uniform_fibers_of_equiv (singleton_product_equiv σ Q').symm)
            (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))))
      (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (prime_power_residue_family_condition.neg_mul_error_bound sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [coordinate_factor_residue_identity]
    exact hN1 X hX
  have hL2 := FiniteIndexData.action_bound_of_square_error hL hN2
  have period_coordinates_2 : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (complex_period_condition.invariant_siegel_family (w := w) 1 t) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
    refine le_congr_mono hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => t (X o)
      rw [valuation_comp_eq X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact sqrt_error_absorption hT (Nat.cast_nonneg _) hσ
  have exponential_coordinates := FiniteIndexData.le_add_right_1 period_coordinates_2 (complex_period_condition.invariant_siegel_family (w := w) (ρ - 1) t)
  refine le_congr_mono exponential_coordinates rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => t (X o)) ⊞₂ (ρ - 1) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => t (X o)) =
    ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => t (X o))
  rw [smul_add_smul_same, add_tsub_cancel_of_le hρ]

end ParameterFamilyControl

theorem uniform_residue_profile_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (h_mem_229 : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc Q' (p α)))
    (J : ∀ α, w.InvariantPairApproximation sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)
      (complex_period_condition.invariant_siegel_family (w := w) ρ t) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_loc_4371 : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_le_1119 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_loc_18580
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_le_1119.ne')⟩
  have h_loc_969 : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos h_le_1119 _)
  have exh_100 : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have log_size_le : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr h_le_1119
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) h_loc_18580.ne']
      apply Real.log_le_log log_size_le
      have := Nat.ceil_lt_add_one h_loc_18580.le
      linarith
    have exc_100 : 10 * Real.log 2 ≤ Real.log sc.T := by
      have h_loc_22508 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← h_loc_22508]
      exact Real.log_le_log (by norm_num) h_loc_4371
    push_cast
    rw [Real.log_mul h_lt_421.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact finite_residue_profile_estimate hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ h_loc_969 exh_100
    (fun α => Classical.choice (hex _ hQQ' exh_100 α)) J t ht ρ hρ

end ExtendedRiemannHypothesis_1.Base.IndexedResidueSets

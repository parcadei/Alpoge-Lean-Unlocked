import P.LocalFactorCongruence_M17143

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField
open w_arith.dyadic_derivation_condition.FinitePlaces_1 w_arith.dyadic_derivation_condition.AlgebraicPoint

namespace w_arith.ValuedFieldExtensions_1

theorem number_field_extension_condition_holds_1 : LocalFieldTower := by
  classical
  intro L K _ _ _ X Δ F N _ _ _ _ s π y T w hc hC hπ h_loc_20176 hT
  obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, a, ha, h_arg_7826⟩ := hC
  intro j b l hl hx hr he hlt
  dsimp only [GradedEquationFamily.transform_graded_equations] at hl hr he hlt ⊢
  obtain ⟨O, hO⟩ := dyadic_derivation_condition.ideal_valuation_comparison F N π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => mem_valuation_domain_of_comparison hπ w.1 O hO ha
  have h_loc_21958 : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have h_loc_8144 : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have h_lt_299 : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hyb : y b ≠ 0 := hc.local_factor_congruence exists_ad_nilpotent_eigenvector_of_row_pairings.1 b fun i => (mem_composite_valuation_iff.1 (hx i).1).1
  have h_loc_12721 : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, h_le_4465⟩ := hx i
    rw [← (hc.specialize_coordinate_ratio_1 i b hyb).2]
    exact h_loc_21958 _ (mem_composite_valuation_iff.1 hm).2 (by rwa [comp_val_apply] at h_le_4465)
  have hE : ∀ l', aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j ∈ s.A ∧
      s.val (aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j) = a j l' / y b ^ Δ.deg j := fun l' =>
    hc.homogeneous_chart_membership (Δ.homogeneous j l') b hyb (h_loc_20176 j l') (ha j l')
  obtain ⟨uniform_points_of_dehomogenization, h_arg_10250⟩ := mem_composite_valuation_iff.1 he
  rw [comp_val_apply] at hlt ⊢
  have hvu : O.valuation (s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j)) < 1 := (hO _ h_arg_10250).2.2 hlt
  have h_loc_18716 : ∀ l', O.valuation (a j l' / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, rea_104⟩ := mem_composite_valuation_iff.1 hrm
    have h_mem_2136 := h_loc_21958 _ rea_104 (by rwa [comp_val_apply] at hrw)
    have heq : aeval X.x (Δ.eqn j l') / X.x b ^ Δ.deg j =
        aeval X.x (Δ.eqn j l') / aeval X.x (Δ.eqn j l) * (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [← (hE l').2, heq, residue_congr_mul s hr1 uniform_points_of_dehomogenization, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_mem_2136)).trans_lt hvu
  rcases h_arg_7826 O (fun c h_loc_6340 => h_loc_21958 c (hT c h_loc_6340).1 (hT c h_loc_6340).2) j b hyb h_loc_12721 with
    ⟨l', hl'⟩ | ⟨x', h_loc_19464, h_arg_3009⟩
  · exact absurd hl' (not_le.2 (h_loc_18716 l'))
  have h_loc_1938 := h_arg_3009 l
  rw [← (hE l).2] at h_loc_1938
  set u := s.val (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) with h_arg_9824
  have h_loc_9611 := Δ.trace_constant_pos
  have h_lt_1113 : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le h_loc_19464 h_loc_9611.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | h_loc_10126
  · rw [hw0, pow_zero] at h_loc_1938
    exact absurd h_loc_1938 (not_le.2 h_lt_1113)
  have h_mem_1438 : x' ∈ O := (O.valuation_le_one_iff x').1 h_loc_19464.le
  have h_loc_16290 := hsub x' h_mem_1438
  have hwx' := finite_place_le_inv_norm_of_lt_one w (h_lt_299 x' h_loc_19464)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have height_cons_one_le_sum : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow h_loc_9611.ne'] at h_loc_1938
        exact (pow_eq_zero_iff h_loc_10126.ne').1 (le_antisymm h_loc_1938 zero_le)
      rw [(Valuation.zero_iff _).1 height_cons_one_le_sum, point_val_zero, map_zero, zero_pow h_loc_10126.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have h_loc_18024 : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have h_mem_2459 : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ h_loc_1938 zero_le
    have hq := hsub _ h_mem_2459
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [valuation_bound_of_curve_expansion π h_arg_10250, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) h_loc_18024]
          rw [residue_congr_mul π hq (pow_mem h_loc_16290 _), valuation_bound_of_curve_expansion π h_loc_16290, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (h_loc_8144 _ h_mem_2459) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (one_lt_abs_norm_height_one w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end w_arith.ValuedFieldExtensions_1

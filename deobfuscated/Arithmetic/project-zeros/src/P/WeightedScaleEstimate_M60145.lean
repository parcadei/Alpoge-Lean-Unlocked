module
public import P.ExistsUniformBallExponent_M02168
public import P.DomainWeightFiberBound_M34272
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResidueClasses_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem weighted_scale_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {κ m MonotoneOrbitBounds C : ℕ} [NeZero MonotoneOrbitBounds] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (h_le_2890 : Real.log MonotoneOrbitBounds ≤ Θ) (h_loc_3903 : Real.log sc.T ≤ Θ) :
    (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m 0 v) id
        (invariant_family_of_fiber (w := w) 0 v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) 0 v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_192 : sc.T ≠ 0 := adj_101.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr adj_101
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_loc_12998 : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : characteristic_locus → EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds, siegel_uniformization_1 X → Ari_102.PrimeLocalAnalysis.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) = MonotoneOrbitBounds ^ κ := by
      simp [EquivariantDomainMap, NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ MonotoneOrbitBounds := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne MonotoneOrbitBounds)
    have hlo_200 : 0 ≤ Real.log MonotoneOrbitBounds := Real.log_nonneg hN1
    calc Ari_102.PrimeLocalAnalysis.H X ≤ Real.log (Fintype.card (EquivariantDomainMap ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)) :=
          entropy_le_log_card_of_loc hX.1
      _ = κ * Real.log MonotoneOrbitBounds := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ h_le_2890 hlo_200 h_le_3767
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have h_le_8390 : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [h_arg_13908]; exact div_pos he0 h_le_8390
  have h_mem_2306 : δ ≤ (sc.T)⁻¹ := by
    rw [h_arg_13908]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := h_mem_2306.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_loc_17929 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [h_arg_13908, mul_div_assoc', div_le_div_iff₀ h_le_8390 (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [h_arg_13908]; field_simp
    rw [this, Real.log_div (mul_pos h_loc_12998 h_le_8390).ne' he0.ne', Real.log_mul h_loc_12998.ne' h_le_8390.ne', Real.log_inv]
    ring
  have h_le_6185 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_loc_12998
  have h_lt_43 : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos h_le_8390
  have h_ne_zero_861 : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) h_ne_zero_861
  have h_le_7653 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have h_le_864 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have ten_101 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right ten_101 hϖ.le
    linarith
  have h_le_5611 : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg h_le_3767 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) 0 v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)))
      ((bounded_weighted_family_estimate v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((bounded_weighted_family_estimate v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    ExtendedRiemannHypothesis_1.rooted_direction_relation.matrix_log_range_estimate (w := w) (m := 0) v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) (bounded_weighted_family_estimate v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
    have hρ : ((marked_fiber_weight_2 m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [marked_fiber_weight_2]
    obtain ⟨u₀, h_mem_1062, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (bounded_weighted_family_estimate v) • ((marked_fiber_weight_2 m 0 v) • y), ?_, ?_⟩
    · refine (h_mem_1062.box ((hy.range.smul (marked_fiber_weight_2 m 0 v)).smul (bounded_weighted_family_estimate v))).mono ?_
      have k : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (((marked_fiber_weight_2 m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul h_loc_8932 (mul_le_mul (hρ.trans hm) h_le_7653 hr0 h_le_3767) (mul_nonneg (marked_fiber_weight_2 m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((bounded_weighted_family_estimate v) • ((invariant_family_of_fiber (w := w) 0 v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)).Y X ⊞₂
          (marked_fiber_weight_2 m 0 v) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o))) ≤ _
      rw [MetricCone.smul_metric_cone_box]
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      have e1 : dist u₀ ((bounded_weighted_family_estimate v) • (invariant_family_of_fiber (w := w) 0 v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((bounded_weighted_family_estimate v) • ((marked_fiber_weight_2 m 0 v) • y)) ((bounded_weighted_family_estimate v) • ((marked_fiber_weight_2 m 0 v) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o))) ≤
          ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (((marked_fiber_weight_2 m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_14963 (marked_fiber_weight_2 m 0 v).2) (bounded_weighted_family_estimate v).2
      have k : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (((marked_fiber_weight_2 m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul h_loc_8932 (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (marked_fiber_weight_2 m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ _
      rw [MetricCone.dist_smul_smul, NNReal.coe_one, one_mul]
      exact h_loc_14963.trans h_mem_2306

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.ResidueClasses_1

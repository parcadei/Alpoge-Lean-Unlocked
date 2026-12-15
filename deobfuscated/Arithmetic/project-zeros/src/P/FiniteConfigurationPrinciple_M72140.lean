module
public import P.InvMemAndExistsLift_M98280
public import P.ExistsNearbyValueWithBoundedFinset_M11510
public import P.ExistsUniformDifferentialPointBound_M94457
public import P.FiniteIndexBoundsMono_M22007
public import P.ExistsChartForParameterFiber_M97304
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def root_scale_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    (∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)) →
    (∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) → (∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) →
    (∀ α j k, matrix_family_prime_weight_condition.scale_index_condition η β k → h_loc_23096 α j k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r α.2 j k) →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_arg_10194 ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.InvariantPairApproximation sc Q ((h_loc_23096 α).concatenate_intervals h η),
      ∀ J' : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q' ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η),
        SquareCornerBounds (change_siegel_modulus h Q' R₀ (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
          (Inv_100.wei_100 fun x => (J' x).toEquivariantApproximation.toInv_100) ((C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C / (scale_by_seven_fifths h * scale_threshold β r))

namespace DiscreteMeasure

theorem valuation_sub_mul_lt_of_close {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem square_corner_bounds_of_one_smul {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e : ℝ}
    (h : SquareCornerBounds y (Inv_100.smul 1 y') e) : SquareCornerBounds y y' e := fun X hX => by
  have h1 : (Inv_100.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem negative_power_le_one_hundredth {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) aev_102.1
  have h_loc_18083 : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ aev_102.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) h_loc_18083

set_option maxHeartbeats 800000 in
theorem exists_root_scale_constants : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    (∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)) →
    (∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) → (∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) →
    (∀ α j k, matrix_family_prime_weight_condition.scale_index_condition η β k → h_loc_23096 α j k = matrix_family_prime_weight_condition.exists_integral_adjoint_separator r α.2 j k) →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_arg_10194 ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.InvariantPairApproximation sc Q ((h_loc_23096 α).concatenate_intervals h η),
      ∀ J' : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q' ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η),
        SquareCornerBounds (change_siegel_modulus h Q' R₀ (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
          (Inv_100.wei_100 fun x => (J' x).toEquivariantApproximation.toInv_100) ((C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) +
            C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C / (scale_by_seven_fifths h * scale_threshold β r)) := by
  obtain ⟨isa_101, hA⟩ := ResidueMeasure_9.exists_finite_scale_exponent_1
  obtain ⟨coordinate_transform, finite_size_condition_1, hB⟩ := BoundedDegreeZeros.exists_nearby_value_with_bounded_finset
  obtain ⟨cS, hS⟩ := NonnegativeMeasureBounds_3.exists_uniform_differential_point_bound
  refine ⟨max isa_101 (max coordinate_transform cS), max finite_size_condition_1 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_23096 Q Q' _ _ R₀ hN hR hst hle h_loc_19966 h_arg_13962 h_loc_969 h_arg_3557 h_le_7345 h_loc_3196
    hq₀ h_le_3710 hR₀ h_arg_8060 J J'
  have hRA := hR.mono (le_max_left isa_101 (max coordinate_transform cS))
  have h_loc_13832 := hR.mono ((le_max_left coordinate_transform cS).trans (le_max_right isa_101 (max coordinate_transform cS)))
  have hRS := hR.mono ((le_max_right coordinate_transform cS).trans (le_max_right isa_101 (max coordinate_transform cS)))
  obtain ⟨h_le_3293, h_loc_10696, h_le_4013, h_le_4697, h_loc_6340, h_le_1171, h2t, h_le_2983⟩ := hS hN hRS.env hRS.weight_coordinate_le_theta hRS.one_div_beta_le
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := hA hN hRA hst hle h_loc_19966 h_le_7345 h_loc_3196 J
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) aev_102.1
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_3196.trans hR.small_scale_le
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have h_loc_24509 : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have h_loc_7320 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ h_loc_969
    have h4 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have hr1 : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (coordinates_of_weight_operator β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_ne_zero_1243 zero_le_one (by linarith)
      linarith
    nlinarith
  have h_loc_5194 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_loc_24509 h_loc_7320
    linarith
  have hnm : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.step_bound
  have exc_101 : 0 < Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) := NNReal.coe_pos.mp (adj_101.trans_le h_loc_10696)
  have h_lt_505 : (0 : ℝ) < scale_threshold β r := Nat.cast_pos.mpr (by have := hN.one_le_rank; unfold scale_threshold; omega)
  have h_loc_21011 : 0 ≤ scale_by_seven_fifths h * scale_threshold β r := mul_nonneg (by unfold scale_by_seven_fifths; linarith [hN.h_pos]) h_lt_505.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition projective_residue_finset (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [projective_residue_finset]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (projective_residue_finset i) : marked_geometric_fiber) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [projective_residue_finset] <;> norm_num
  have h_loc_1720 : ∀ i : Fin 3, SquareCornerBounds (change_box_modulus (β := β) (some (projective_residue_finset i)) Q'
      (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
      (Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q') (some (projective_residue_finset i)) (2 * r : ℝ≥0)
        (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)))
      ((((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 *
        Real.sqrt (Fintype.card (AdmissibleScale Φ β r)))) :=
    fun i => FiniteIndexData.SquareCornerBounds.smul _ (complex_period_condition.square_corner_comparison (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (q' := fun _ => Q')
      (some (projective_residue_finset i)) (2 * r : ℝ≥0) h_loc_16190)
  have hme_108 := FiniteIndexData.SquareCornerBounds.has_100 projective_residue_finset_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num : 0 < 3) exc_101 R₀ h_loc_1720
  have h_loc_21546 : ∀ (_ : Fin 3) (_ : AdmissibleScale Φ β r),
      (3 : ℝ) ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ h_loc_969
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [neg_three_quarters_lt_im, hp]
  have h_loc_7742 : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr exc_101), Real.coe_toNNReal _ h_loc_21011]
    linarith
  have submodule_criterion := complex_period_condition.lattice_point_height_bound_1 (k := 3) aev_102 projective_residue_finset_injective le_rfl (by push_cast; linarith) exists_ad_nilpotent_eigenvector_of_row_pairings
    ⟨fun i => by fin_cases i <;> simp [projective_residue_finset] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r)) h_loc_10696 h_le_4013 R₀ h_arg_8060 h_le_4697 (fun i => some (projective_residue_finset i)) hnd
    (fun _ => (scale_threshold β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_loc_6340) (g := fun _ => ResidueMeasure_9.inv_mem_and_exists_lift h η β r h_loc_23096)
    (fun _ x => (invariant_pair_approx x).concatenate_intervals) (fun _ x => (invariant_pair_approx x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => h_loc_2990)
    (fun _ => invariant_pair_approx) Q' h_loc_21546 hq₀ (o := prime_power_residue_family_condition.neg_mul_error_bound sc 5) (negative_power_le_one_hundredth aev_102)
    (fun i => FiniteTypeMeasure_2.finite_index_bounds_mono (complex_period_condition.invariant_pair_estimate aev_102 (some (projective_residue_finset i)) (hnd i) (2 * r : ℝ≥0)
      ((scale_threshold β r : ℝ≥0)⁻¹) h_loc_6340 invariant_pair_approx (fun _ => hq₀) (fun _ => h_loc_5194) hnm) h_loc_7742)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η)
    (fun x => (J' x).concatenate_intervals) (fun x => (J' x).le_one) J' _ (hB hN h_loc_13832 hst hle h_loc_19966)
  have hfin := valuation_sub_mul_lt_of_close hme_108 (square_corner_bounds_of_one_smul submodule_criterion)
  intro X hX
  refine (hfin X hX).trans ?_
  have h_loc_8969 : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (scale_threshold β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ h_lt_505.ne'
  have first_period_eq : (0 : ℝ) ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg _)
  have hCB : finite_size_condition_1 ≤ max finite_size_condition_1 0 := le_max_left _ _
  have h_loc_19225 : 0 ≤ max finite_size_condition_1 0 := le_max_right _ _
  have a0 : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 *
      Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) = prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, h_loc_8969, one_mul]
  have a1 := mul_le_mul_of_nonneg_right h_le_1171 first_period_eq
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg h_le_2983 first_period_eq)
  have le_one_sub_inv_mul := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs first_period_eq)
  have iterate_two_pow_le_ack := mul_nonneg hs first_period_eq
  have iterate_ack_le_higher_ack := mul_nonneg h_loc_19225 (mul_nonneg h_le_2983 first_period_eq)
  have a7 : 0 ≤ (max finite_size_condition_1 0 + 100) / (scale_by_seven_fifths h * scale_threshold β r) := div_nonneg (by linarith) h_loc_21011
  have a2 := mul_nonneg h_le_2983 first_period_eq
  have h_loc_15340 := mul_nonneg h_loc_19225 (mul_nonneg hs first_period_eq)
  have h_le_7923 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have iterate_ack_six_le_ack_eight := mul_nonneg h_loc_19225 (h_le_2983.trans h_le_7923)
  rw [a0]
  linarith [a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, h_loc_15340, a7, iterate_ack_six_le_ack_eight, h2t, h_le_7923, h_le_2983]

end DiscreteMeasure

theorem finite_configuration_principle : root_scale_condition := by
  obtain ⟨c, C, hC⟩ := DiscreteMeasure.exists_root_scale_constants
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_23096 Q Q' _ _ R₀ hN hR hst hle h_loc_19966 h_mem_156 h_loc_969 h_mem_229 h_le_7345 h_loc_3196
    hq₀ h_le_3710 hR₀ h_arg_8060 J J' X hX
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.exists_small_power_specialization.1
  have h_le_7923 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (by linarith) _
  have h_loc_21011 : 0 ≤ scale_by_seven_fifths h * scale_threshold β r := mul_nonneg (by unfold scale_by_seven_fifths; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle h_loc_19966 h_mem_156 h_loc_969 ((Real.rpow_le_rpow_of_exponent_le pol_110 (le_max_left _ _)).trans h_mem_229) h_le_7345 h_loc_3196 hq₀ h_le_3710 hR₀ h_arg_8060 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg _)
  have mem_of_coeff_mem : C ≤ max C 0 := le_max_left _ _
  have h_loc_14170 : 0 ≤ max C 0 := le_max_right _ _
  have evr_100 : C * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ max C 0 * prime_power_residue_family_condition.neg_mul_error_bound sc 7 :=
    (mul_le_mul_of_nonneg_right mem_of_coeff_mem h_le_2983).trans (mul_le_mul_of_nonneg_left h_le_7923 h_loc_14170)
  have blm_100 : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right mem_of_coeff_mem hs
  have def_100 : C / (scale_by_seven_fifths h * scale_threshold β r) ≤ max C 0 / (scale_by_seven_fifths h * scale_threshold β r) := div_le_div_of_nonneg_right mem_of_coeff_mem h_loc_21011
  have par_102 : 0 ≤ max C 0 * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := mul_nonneg h_loc_14170 (h_le_2983.trans h_le_7923)
  have auxiliary_height_bound := mul_le_mul_of_nonneg_right (add_le_add evr_100 blm_100) hM
  have polynomial_matrix_data_1 : C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ max C 0 * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := mul_le_mul_of_nonneg_right mem_of_coeff_mem (h_le_2983.trans h_le_7923)
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

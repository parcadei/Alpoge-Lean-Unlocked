module
public import P.FiniteMeasureScaleBounds_M03453
public import P.InvariantPairEstimate_M07945
public import P.ScaleRootCertificateLeOne_M60501
public import P.OperatorCoordinateWeightLeOne_M07714
public import P.FinsetSumMemCone_M52545
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueMeasure_9

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def coordinate_ratio_weight (β : ℝ) (r : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) : ℝ≥0 :=
  ((coordinates_of_weight_operator β r - l + r : ℕ) : ℝ≥0) / (((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def inv_mem_and_exists_lift {Φ : Type} (h η β : ℝ) (r : ℕ) (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate) : AdmissibleScale Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => coordinate_ratio_weight β r x.2 • (h_loc_23096 x.1).concatenate_intervals h η

theorem exists_finite_scale_exponent_1 : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {Q : ℕ} [NeZero Q],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    (∀ α j k, (h_loc_23096 α j k : ℝ) ≤ r * ((h_loc_23096 α j k : ℝ) - h_loc_23096 α (j + 1) k)) →
    (∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k) → (∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) →
    h_arg_10194 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.InvariantPairApproximation sc Q ((h_loc_23096 α).concatenate_intervals h η),
      ∃ invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q (inv_mem_and_exists_lift h η β r h_loc_23096 x),
        SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
          (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
          ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc h_loc_23096 Q _ hN hR h_loc_19363 hle _ hlo hhi J
  have h_loc_13512 : ∀ l : Fin (coordinates_of_weight_operator β r + 1), coordinate_ratio_weight β r l ≤ 1 := fun l => by
    unfold coordinate_ratio_weight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show coordinates_of_weight_operator β r - (l : ℕ) + r ≤ coordinates_of_weight_operator β r - (l : ℕ) + 2 * r by omega)
  have h_loc_2816 : ∀ x : AdmissibleScale Φ β r, (coordinate_ratio_weight β r x.2 • h_loc_23096 x.1).AffineRelationSystem r k₀ (integer_threshold η) := fun x =>
    ResidueLimits.scale_root_estimate hN (i := x.1.2) _ (h_loc_13512 x.2) (h_loc_19363 x.1) (hle x.1)
  have h_loc_16190 : ∀ x : AdmissibleScale Φ β r, Nonempty (w.InvariantPairApproximation sc Q (inv_mem_and_exists_lift h η β r h_loc_23096 x)) := fun x => by
    have hs := (hR.exists_uniform_prime_thresholds _ (h_loc_2816 x)).1 Q hlo hhi
    rw [ResidueLimits.smul_concatenate_intervals] at hs
    exact hs
  refine ⟨fun x => (h_loc_16190 x).some, ?_⟩
  set invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q (inv_mem_and_exists_lift h η β r h_loc_23096 x) := fun x => (h_loc_16190 x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.one_le_rank
  have h_lt_505 : (scale_threshold β r : ℝ≥0) ≠ 0 := by
    unfold scale_threshold; exact_mod_cast (show coordinates_of_weight_operator β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (coordinates_of_weight_operator β r + 1), (scale_threshold β r : ℝ≥0) * operator_coordinate_weight β r l = ((coordinates_of_weight_operator β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold operator_coordinate_weight; rw [mul_div_cancel₀ _ h_lt_505]
  have hd : ∀ l : Fin (coordinates_of_weight_operator β r + 1),
      (((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * coordinate_ratio_weight β r l = ((coordinates_of_weight_operator β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold coordinate_ratio_weight; rw [mul_div_cancel₀]; positivity
  have h_loc_19040 : ∀ x : AdmissibleScale Φ β r,
      SquareCornerBounds (Inv_100.smul ((scale_threshold β r : ℝ≥0) * operator_coordinate_weight β r x.2) (J x.1).toEquivariantApproximation.toInv_100)
        (Inv_100.smul ((((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (invariant_pair_approx x).toEquivariantApproximation.toInv_100)
        (2 * (scale_threshold β r : ℝ) * s) := fun x X hX => by
    have hcd : ((scale_threshold β r : ℝ≥0) * operator_coordinate_weight β r x.2) • (h_loc_23096 x.1).concatenate_intervals h η =
        ((((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • inv_mem_and_exists_lift h η β r h_loc_23096 x := by
      show _ = _ • (coordinate_ratio_weight β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (ResidueLimits.dist_smul_invariant_family (J x.1) (invariant_pair_approx x) _ _ hcd hX).trans ?_
    have h1 : (((scale_threshold β r : ℝ≥0) * operator_coordinate_weight β r x.2 : ℝ≥0) : ℝ) ≤ scale_threshold β r := by
      rw [hc]; unfold scale_threshold; push_cast; exact_mod_cast (show coordinates_of_weight_operator β r - (x.2 : ℕ) + r ≤ coordinates_of_weight_operator β r + 2 * r by omega)
    have h2 : ((((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ scale_threshold β r := by
      have h2' : ((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (scale_threshold β r : ℝ) := by
        unfold scale_threshold; exact_mod_cast (show coordinates_of_weight_operator β r - (x.2 : ℕ) + 2 * r ≤ coordinates_of_weight_operator β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : characteristic_locus → AdmissibleScale Φ β r → ZMod Q, siegel_uniformization_1 X →
      (Inv_100.smul (scale_threshold β r : ℝ≥0) (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100))).Y X =
        (Inv_100.wei_100 fun x : AdmissibleScale Φ β r =>
          Inv_100.smul ((scale_threshold β r : ℝ≥0) * operator_coordinate_weight β r x.2) (J x.1).toEquivariantApproximation.toInv_100).Y X := fun X hX => by
    show (scale_threshold β r : ℝ≥0) • _ = _
    rw [FiniteMeasure_2.admissible_shear_preimage _ X hX]
    show (scale_threshold β r : ℝ≥0) • prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [com_125.smul_finset_sum_character]
    refine finset_sum_character_congr_1 fun x _ => ?_
    show (scale_threshold β r : ℝ≥0) • (operator_coordinate_weight β r x.2 • _) = ((scale_threshold β r : ℝ≥0) * operator_coordinate_weight β r x.2) • _
    rw [mul_smul]
  have hlo_101 : 2 * s ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
    have adj_101 : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.exists_small_power_specialization.2.2
    have h_loc_7521 : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.exists_small_power_specialization.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have h_loc_4145 : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add adj_101, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add adj_101]; norm_num
      have h_loc_15676 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos adj_101 _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.ramification_index_pos; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [h_loc_4145]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (h_loc_7521.trans h_loc_15676) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.ramification_index_pos; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (FiniteIndexData.SquareCornerBounds.wei_100 h_loc_19040 X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ scale_threshold β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (AdmissibleScale Φ β r) : ℝ) * (2 * (scale_threshold β r : ℝ) * s) ^ 2 =
      (2 * (scale_threshold β r : ℝ) * s) ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (scale_threshold β r : ℝ) * s * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))
      = (scale_threshold β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by ring
    _ ≤ (scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by gcongr

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueMeasure_9

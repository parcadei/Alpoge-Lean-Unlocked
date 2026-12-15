module
public import P.SmulConcatenateIntervals_M16458
public import P.ProfileComparisonSmulSelf_M57933

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem abs_projective_residue_le_two (v : Fin 3) : ∀ u : ℤ, (some (projective_residue_finset v) : marked_geometric_fiber) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [projective_residue_finset]

theorem one_le_weight_index {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) : 1 ≤ coordinates_of_weight_operator β r := by
  unfold coordinates_of_weight_operator
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.beta_condition
  linarith

theorem weight_scale_card_lower_bound {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : FiniteScaleParameters h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) ∧
      (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by
  have h1 := one_le_weight_index hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (AdmissibleScale Φ β r) = Fintype.card Φ * (r + 1) * (coordinates_of_weight_operator β r + 1) := by
    simp [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : coordinates_of_weight_operator β r + 2 * r ≤ Fintype.card (AdmissibleScale Φ β r) := by
      rw [hc]
      have : (r + 1) * (coordinates_of_weight_operator β r + 1) ≤ Fintype.card Φ * (r + 1) * (coordinates_of_weight_operator β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem prime_power_residue_finset_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {RationalGradedStabilizer Q : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] (hN : FiniteScaleParameters h η β r k₀) (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (hM : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η))
    (invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((ModularMeasure_5.root_certificate_of_scale h η β r k₀ x).concatenate_intervals h η)) {δ : ℝ}
    (h_loc_19040 : SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx) δ)
    (hQ : 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (exh_100 : Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q)
    (hX : siegel_uniformization_1 X) :
    Real.sqrt (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) -
        prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) - δ / (scale_threshold β r : ℝ) ≤
      isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X) := by
  obtain ⟨hnm, hρ⟩ := weight_scale_card_lower_bound (Φ := Φ) hN
  have pol_110 : (1 : ℝ) ≤ sc.T := by
    have hlo_156 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact hlo_156.trans aev_102.1
  have h_loc_21546 : 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ RationalGradedStabilizer := by
    refine le_trans ?_ hQ
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [neg_three_quarters_lt_im, hp]
  have hl := marked_fiber_approximation_bound (w := w) (Φ := Φ × Fin (r + 1)) (m := coordinates_of_weight_operator β r) (Q := RationalGradedStabilizer) (Q' := Q) aev_102
    (some (projective_residue_finset v)) (abs_projective_residue_le_two v) (2 * r : ℝ≥0) (hρ.trans hM) invariant_pair_approx h_loc_21546 hQ' exh_100 hM X hX
  have hsum : (∑ α : AdmissibleScale Φ β r, ((((coordinates_of_weight_operator β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      profile_comparison sc.n ((ModularMeasure_5.root_certificate_of_scale h η β r k₀ α).concatenate_intervals h η) ((ModularMeasure_5.root_certificate_of_scale h η β r k₀ α).concatenate_intervals h η)) =
      (scale_threshold β r : ℝ) ^ 2 * ∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
        ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← profile_comparison_smul_self, ← ModularMeasure_5.smul_concatenate_intervals, ModularMeasure_5.root_certificate_scale_smul hN x, ModularMeasure_5.smul_concatenate_intervals, profile_comparison_smul_self]
    simp
  rw [hsum] at hl
  have h_lt_505 : (0 : ℝ) < scale_threshold β r := by
    have := one_le_weight_index hN
    unfold scale_threshold
    exact_mod_cast (by omega : 0 < coordinates_of_weight_operator β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_lt_505.le] at hl
  have hE := complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0) h_loc_19040 X hX
  have h_loc_16003 := dist_triangle ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
      (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)).Y X)
    ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
      (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))).Y X) 0
  rw [dist_comm] at hE
  have h_loc_1720 : isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X) =
      (scale_threshold β r : ℝ)⁻¹ * isi_100 ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
        (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))).Y X) := by
    change isi_100 (((scale_threshold β r : ℝ≥0))⁻¹ • _) = _
    rw [gauss_valuation_smul]
    simp
  rw [h_loc_1720]
  unfold isi_100 at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (scale_threshold β r : ℝ)⁻¹ := inv_pos.2 h_lt_505
  have key : (scale_threshold β r : ℝ) * Real.sqrt (∑ x : AdmissibleScale Φ β r, profile_comparison sc.n ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)
      ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) - prime_power_residue_family_condition.neg_mul_error_bound sc 5 - δ ≤
      dist ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
        (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ h_lt_505.ne', one_mul] at this
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.PrimeMeasure_11

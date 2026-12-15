module
public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.SmulConcatenateIntervals_M16458
public import P.ExistsChartForParameterFiber_M97304
public import P.InvariantPairEstimate_M07945
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

theorem exists_uniform_finite_scale_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q →
    ∀ (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (Φ := Φ) (β := β) (r := r) h η k₀ x).concatenate_intervals h η))
      (invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      SquareCornerBounds (Inv_100.smul (scale_threshold β r : ℝ≥0) (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx)
          ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) →
      ∀ i : Fin 3, wit_102 (change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset i)) Q
        (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)) (sc.G ^ 2) (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q _ _ hN hR hS J invariant_pair_approx h_loc_19040 i
  have hT := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hβ := hN.beta_condition
  have h_loc_1360 := hN.beta_le_one_twentieth
  have h_loc_3724 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_loc_12609 : 1200 * (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have hc : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have h_lt_112 : (1 : ℝ) ≤ scale_threshold β r := by
    unfold scale_threshold
    push_cast
    linarith
  have h_le_3767 : (coordinates_of_weight_operator β r : ℝ) ≤ Θ := hR.weight_coordinate_le_theta
  have theta_pow_le_scale_1 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h_le_8206 : 0 ≤ Θ := le_trans h_loc_3724 h_le_3767
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.power_le_tensor_height
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h_le_8206 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h_le_8206 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have h_le_7763 : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have det_eq_weight_two_minor : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ h_lt_112
    have h_le_4404 : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [h_le_4404, det_eq_weight_two_minor]
    have hss := mul_le_mul_of_nonneg_right h_le_7763 (le_trans (by norm_num) h_le_7763)
    linarith
  have wed_100 : ∀ u : ℤ, some (projective_residue_finset i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [projective_residue_finset]
  have hQ' : ∀ _α : AdmissibleScale Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have h_mem_2499 : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.tau_pos.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     h_loc_10516 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_mem_608 : (Q : ℝ) ≤ RationalGradedStabilizer := by
    have a1 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left h_lt_421.le hk) hS.1
  have exh_100 : ∀ _α : AdmissibleScale Φ β r, Real.log RationalGradedStabilizer + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log h_lt_421 h_mem_608]
  have hnm : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have hE := complex_period_condition.invariant_pair_estimate (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => RationalGradedStabilizer) (Q' := fun _ => Q) hT
    (some (projective_residue_finset i)) wed_100 (2 * r : ℝ≥0) ((scale_threshold β r : ℝ≥0)⁻¹) hρ invariant_pair_approx hQ' exh_100 hnm
  have hn1 := complex_period_condition.square_corner_comparison (q' := fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0) h_loc_19040
  have hn2 := FiniteIndexData.SquareCornerBounds.smul ((scale_threshold β r : ℝ≥0)⁻¹) hn1
  have h_le_2035 : Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul adj_101] at h1
    calc Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left h_le_2035 (Real.rpow_nonneg adj_101 _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_16477 : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((scale_threshold β r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 *
      Real.sqrt (Fintype.card (AdmissibleScale Φ β r))) = prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [h_loc_16477] at hd
  calc dist u ((change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X)
      ≤ dist u ((Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0)
          (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx))).Y X) +
        dist ((Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset i)) (2 * r : ℝ≥0)
          (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) invariant_pair_approx))).Y X)
          ((change_box_modulus (Φ := Φ) (β := β) (r := r) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y X) :=
        dist_triangle _ _ _
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd hlo_101)
    _ = 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_3

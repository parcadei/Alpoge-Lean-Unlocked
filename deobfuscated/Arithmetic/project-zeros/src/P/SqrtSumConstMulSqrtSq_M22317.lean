module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.InvariantPairMidpointEstimate_M69813
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.ResidueSetMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def smul_pair_approximation {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.InvariantPairApproximation sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (Inv_100.smul c J.toEquivariantApproximation.toInv_100).eqv
  mean := (Inv_100.smul c J.toEquivariantApproximation.toInv_100).mean
  fix := (Inv_100.smul c J.toEquivariantApproximation.toInv_100).fix
  approx X hX := w.weighted_fiber_estimate_smul_1 (J.approx X hX) hc (by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    show dist (c • w.A.map_105 P (J.Y X)) (w.con_100 P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.cone_smul_coeff P J.concatenate_intervals c hE.1, MetricCone.dist_smul_smul]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  concatenate_intervals := J.concatenate_intervals.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  measure_eq_1 := J.measure_eq_1

theorem weighted_product_coordinatewise_apply (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, Inv_100 w (Γ α))
    (X : characteristic_locus → ∀ α, Γ α) : (Inv_100.smul c (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 fun α => Inv_100.smul c (F α)).Y X := by
  show c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y fun o => X o α) =
    prime_power_fiber_scaling_finset_sum Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold prime_power_fiber_scaling_finset_sum
  induction (Finset.univ : Finset σ).toList with
  | nil => exact MetricCone.smul_zero_1 c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, MetricCone.smul_metric_cone_box, ih]

theorem sqrt_sum_const_mul_sqrt_sq (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem neg_mul_error_add_le (hT : modular_divisibility_data_condition_1 sc) : 3 * neg_mul_error_bound sc 2 + neg_mul_error_bound sc 3 ≤ neg_mul_error_bound sc 4 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have h_mem_894 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h23 : neg_mul_error_bound sc 2 ≤ neg_mul_error_bound sc 3 := by
    unfold neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_20011 : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) adj_101
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have finite_prime_condition_of_max_valuation_diff : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← finite_prime_condition_of_max_valuation_diff]
    exact Real.rpow_le_rpow (by positivity) h_loc_20011 (by norm_num)
  have hsplit : neg_mul_error_bound sc 3 = neg_mul_error_bound sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold neg_mul_error_bound
    rw [← Real.rpow_neg h_mem_894.le, ← Real.rpow_add h_mem_894]
    norm_num
  have h_loc_8819 : (0 : ℝ) < neg_mul_error_bound sc 4 := by unfold neg_mul_error_bound; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : neg_mul_error_bound sc 3 ≤ neg_mul_error_bound sc 4 / 4 := by
    rw [hsplit]
    calc neg_mul_error_bound sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ neg_mul_error_bound sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv h_loc_8819.le
      _ = neg_mul_error_bound sc 4 / 4 := by ring
  linarith

theorem residue_moment_family_compare {a : σ → ℕ → ℝ → ℝ≥0} (hT : modular_divisibility_data_condition_1 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ResidueCellEstimate w sc (q α) (a α)) (ζ' : ∀ α, ResidueCellEstimate w sc (q' α) (a α)) (hζ : ∀ α, ResidueMomentBounds (ζ α))
    (hζ' : ∀ α, ResidueMomentBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.InvariantPairApproximation sc (Q α) (a α))
    (h_loc_9413 : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (h_arg_13853 : ∀ α, w.InvariantPairApproximation sc (q' α) (a α)) :
    SquareCornerBounds (square_corner_bounds_map_1 (1 / 2) q' (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100))))
      (Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)))
      (neg_mul_error_bound sc 4 * √(Fintype.card σ)) := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have h_mem_894 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have h_le_4922 : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have h_loc_6340 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) adj_101
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have neg_three_quarters_lt_im : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have h_loc_16590 : ∀ α, w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => smul_pair_approximation (_J α) _ hc1
  have h_loc_12660 : ∀ α, w.InvariantPairApproximation sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    neg_three_quarters_lt_im α ▸ smul_pair_approximation (_J α) _ h_le_4922
  have h_loc_21535 : ∀ α, w.InvariantPairApproximation sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => smul_pair_approximation (h_loc_9413 α) _ hc1
  have h_loc_13354 : ∀ α, w.InvariantPairApproximation sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    neg_three_quarters_lt_im α ▸ smul_pair_approximation (h_loc_9413 α) _ h_le_4922
  have h_loc_11364 : ∀ α, w.InvariantPairApproximation sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => smul_pair_approximation (h_arg_13853 α) _ hc1
  have h_loc_20753 : ∀ α, w.InvariantPairApproximation sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    neg_three_quarters_lt_im α ▸ smul_pair_approximation (h_arg_13853 α) _ h_le_4922
  have h_loc_1783 : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) (hQ α)
  have h_loc_10235 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) integral_base_eq) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_loc_1783 α)) (h_loc_21966 α)
  have h_loc_5769 : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_loc_10235 α)) (hlq α)
  have h_loc_17548 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (h_loc_10235 α) (by positivity)) (hQ α)
  choose h_arg_12691 _ h_le_3679 using fun α => exists_residue_cell_with_moment_bounds hT (hlq α) (h_loc_21535 α)
  choose h_arg_11256 _ h_mem_2307 using fun α => exists_residue_cell_with_moment_bounds hT (hlq α) (h_loc_13354 α)
  choose h_arg_774 _ h_arg_4245 using fun α => exists_residue_cell_with_moment_bounds hT (h_loc_5769 α) (h_loc_11364 α)
  choose h_arg_6667 _ h_arg_14156 using fun α => exists_residue_cell_with_moment_bounds hT (h_loc_5769 α) (h_loc_20753 α)
  have hA := fun α => invariant_pair_midpoint_estimate (1 / 2) (hQ α) (h_loc_21966 α) hT (_J α) (h_loc_16590 α) (h_loc_12660 α) (h_mem_2307 α) (hζ α) (h_le_3679 α)
  have hA' := fun α => invariant_pair_midpoint_estimate (1 / 2) (h_loc_17548 α) (h_loc_21966 α) hT (_J α) (h_loc_16590 α) (h_loc_12660 α) (h_arg_14156 α) (hζ' α) (h_arg_4245 α)
  have h_lt_179 : 0 ≤ neg_mul_error_bound sc 2 := by unfold neg_mul_error_bound; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * neg_mul_error_bound sc 2 with double_block_equiv_1
  have h_loc_13730 : 0 ≤ E2 := by rw [double_block_equiv_1, hc]; positivity
  have h_loc_9883 : SquareCornerBounds (Inv_100.wei_100 fun α => Inv_100.smul (1 / 2) (ζ α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_12691 α).toInv_100)
      (E2 * √(Fintype.card σ)) := by
    have h := FiniteIndexData.SquareCornerBounds.wei_100 (e := fun _ => E2) hA
    beta_reduce at h
    rwa [sqrt_sum_const_mul_sqrt_sq E2 h_loc_13730] at h
  have h_loc_21241 : SquareCornerBounds (Inv_100.wei_100 fun α => Inv_100.smul (1 / 2) (ζ' α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_774 α).toInv_100)
      (E2 * √(Fintype.card σ)) := by
    have h := FiniteIndexData.SquareCornerBounds.wei_100 (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [sqrt_sum_const_mul_sqrt_sq E2 h_loc_13730] at h
  have hB := residue_cell_comparison (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) h_loc_6340 hc1 hT hσ h_arg_12691 h_arg_774 h_le_3679 h_arg_4245 hq hQ h_loc_21966 h_loc_16590
  have h_loc_19040 : SquareCornerBounds (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
      (square_corner_bounds_map (1 / 2) id (Inv_100.wei_100 fun α => (h_arg_12691 α).toInv_100)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100))).Y X =
        (1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X := rfl
    have e2 : (square_corner_bounds_map (1 / 2) id (Inv_100.wei_100 fun α => (h_arg_12691 α).toInv_100)).Y X =
        (Inv_100.wei_100 fun α => (h_arg_12691 α).toInv_100).Y X ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := rfl
    rw [e1, e2, binary_sum_comm ((Inv_100.wei_100 fun α => (h_arg_12691 α).toInv_100).Y X)]
    refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
    rw [dist_self, zero_add, weighted_product_coordinatewise_apply]
    exact h_loc_9883 X hX
  intro V hV
  have hV2 : siegel_uniformization_1 fun o => (V o).2 := uniformization_right (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := prime_power_residue_family_condition.SquareCornerBounds.square_corner_bounds_map_1 (q' := q') (1 / 2) h_loc_19040 V hV
  have h2 := hB V hV
  have h3 : dist ((Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.wei_100 fun α => (h_arg_774 α).toInv_100)).Y V)
      ((Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) (Inv_100.smul (1 / 2) (Inv_100.wei_100 fun α => (ζ' α).toInv_100))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have spe_100 : ∀ (y : Inv_100 w (∀ α, ZMod (q' α))),
        (Inv_100.box (Inv_100.differential_height_data_of_coordinates_2 (1 / 2)) y).Y V =
          (Inv_100.differential_height_data_of_coordinates_2 (1 / 2) : Inv_100 w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [spe_100, spe_100]
    refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
    rw [dist_self, zero_add, weighted_product_coordinatewise_apply, dist_comm]
    exact h_loc_21241 _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := neg_mul_error_add_le hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + neg_mul_error_bound sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * neg_mul_error_bound sc 2 + neg_mul_error_bound sc 3) * √(Fintype.card σ) := by rw [double_block_equiv_1, hc]; ring
    _ ≤ neg_mul_error_bound sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.ResidueSetMeasure_1

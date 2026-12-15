module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.SiegelScaleEstimate_M48164
public import P.ExistsUniformDifferentialPointBound_M94457
public import P.FiniteIndexBoundsMono_M22007
public import P.LatticePointHeightEstimate_M82320
public import P.RealParameterBound_M99192
public import P.InvariantPairFamilyEstimate_M15877
public import P.AdjacentNormDifferenceLe_M58997
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.PrimeWeightCutoff
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem invariant_siegel_family_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : Inv_100 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : Full_1.siegel_scale_estimate sc τ' y yp e) (he : e ≤ e') : Full_1.siegel_scale_estimate sc τ' y yp e' :=
  fun X hX => indexed_polynomial_family_parameter_condition.hol_101.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem prime_error_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (h_le_3293 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_8971 : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h_le_3293 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le] at h_loc_8971
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have he : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add adj_101]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) adj_101.le

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.PrimeWeightCutoff

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

theorem finite_scale_implies_measure_bounds : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → rational_scale_bound β r sc h_arg_10194 US RationalGradedStabilizer Q →
    ∀ (invariant_pair_approx : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      Full_1.siegel_scale_estimate sc (sc.τ / sc.T) (eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α) (fun P => residue_weight_element h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
        FiniteIndexData.cartier_image_condition (eval_sum_elim_eq_algebra_map_mul h η β r k₀ Q invariant_pair_approx α) (sc.G ^ 4) (sc.G ^ 30) (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  obtain ⟨cS, hS⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.NonnegativeMeasureBounds_3.exists_uniform_differential_point_bound
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q _ _ hN hR hSd invariant_pair_approx α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨h_le_3293, h_loc_10696, h_le_4013, h_le_4697, h_loc_6340, h_le_1171, h2t, h_le_2983⟩ := hS hN hRS.env hRS.weight_coordinate_le_theta hRS.one_div_beta_le
  obtain ⟨h_le_4957, h_arg_13734, h_arg_11131, h_le_4890, h_loc_13687⟩ := hSd
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) aev_102.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  obtain ⟨identity_matrix_embedding, h_loc_20585, h_arg_329, -, -, -⟩ := neg_mul_error_comparison aev_102
  have h_loc_18332 : prime_power_residue_family_condition.neg_mul_error_bound sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_3914 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_nonneg adj_101.le _
  have h_loc_22993 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_19625 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 := le_trans (le_mul_of_one_le_left h_le_2983 h_loc_22993) identity_matrix_embedding
  have h_loc_5008 : (0 : ℝ) < RationalGradedStabilizer := Nat.cast_pos.mpr (NeZero.pos RationalGradedStabilizer)
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (coordinates_of_weight_operator β r)]
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := by
    refine le_trans ?_ h_le_4957
    have h4 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have h1 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_ne_zero_1243 zero_le_one (by linarith)
      linarith
    nlinarith
  have h_le_1508 : 0 ≤ Real.log RationalGradedStabilizer := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne RationalGradedStabilizer))
  have h_le_4631 : Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_1545 : Real.log Q ≤ Real.log RationalGradedStabilizer := Real.log_le_log h_ne_zero_368 h_loc_18063
  have h_loc_5194 : Real.log RationalGradedStabilizer + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_le_231 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.tau_pos]
  have exc_101 : 0 < mem_103 h β r := NNReal.coe_pos.mp (adj_101.trans_le h_loc_10696)
  have h_lt_505 : (0 : ℝ) < scale_threshold β r := Nat.cast_pos.mpr (by have := hN.one_le_rank; unfold scale_threshold; omega)
  have h_loc_21011 : 0 ≤ scale_by_seven_fifths h * scale_threshold β r := mul_nonneg (by unfold scale_by_seven_fifths; linarith [hN.h_pos]) h_lt_505.le
  have trace_bound_of_entry_bounds : ((mem_103 h β r : ℝ≥0) : ℝ) = scale_by_seven_fifths h * scale_threshold β r := Real.coe_toNNReal _ h_loc_21011
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans (h_loc_10696.trans h_le_4013)
  have integral_base_eq : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) aev_102.1)
  have integral_extension_eq : (4 : ℝ) ≤ sc.G := integral_base_eq.trans (h_loc_10696.trans h_le_4013)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition projective_residue_finset (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [projective_residue_finset]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (projective_residue_finset i) : marked_geometric_fiber) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [projective_residue_finset] <;> norm_num
  have log_height_le_of_size_bound : (∀ i, (|projective_residue_finset i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [projective_residue_finset] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (coordinates_of_weight_operator β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
    have h_le_4404 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [h_loc_6340, h_le_4404, hi, hr]
  have h_loc_21546 : (3 : ℝ) ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ RationalGradedStabilizer := by
    refine le_trans ?_ h_le_4957
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right neg_three_quarters_lt_im hp
    calc (3 : ℝ) ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ coordinates_of_weight_operator β r * (((coordinates_of_weight_operator β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ coordinates_of_weight_operator β r * (((coordinates_of_weight_operator β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 ≤ (ultrascale_index h β r sc : ℝ) := by
    unfold ultrascale_index
    push_cast
    linarith [Nat.le_ceil (scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2)]
  have h_loc_7742 : sc.G ^ 2 ≤ (ultrascale_index h β r sc : ℝ) / ((mem_103 h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr exc_101), trace_bound_of_entry_bounds]
    linarith
  have h_loc_22470 : (ultrascale_index h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_loc_21011 (sq_nonneg sc.G))
    have h_le_2439 : scale_by_seven_fifths h * scale_threshold β r ≤ sc.G := trace_bound_of_entry_bounds ▸ h_le_4013
    have h3 : scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_le_2439 (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ continuous_matrix_eq
      have h_loc_24111 : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right integral_extension_eq (by positivity)
      have finite_prime_condition_of_max_valuation_diff : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold ultrascale_index
    push_cast
    linarith
  have ho : ∀ i : Fin 3, wit_102 (Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q)
      (some (projective_residue_finset i)) (2 * r : ℝ≥0) (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => invariant_pair_approx (α, b.2))))
      ((ultrascale_index h β r sc : ℝ) / ((mem_103 h β r : ℝ≥0) : ℝ)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := fun i =>
    FiniteTypeMeasure_2.finite_index_bounds_mono (complex_period_condition.invariant_pair_estimate aev_102 (some (projective_residue_finset i)) (hnd i) (2 * r : ℝ≥0)
      ((scale_threshold β r : ℝ≥0)⁻¹) h_loc_6340 (fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => invariant_pair_approx (α, b.2)) (Q' := fun _ => Q)
      (fun _ => h_le_231) (fun _ => h_loc_5194) hnm) h_loc_7742
  have h_loc_3362 := complex_period_condition.lattice_point_height_estimate (k := 3) aev_102 projective_residue_finset_injective le_rfl (by push_cast; linarith) exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound
    (mem_103 h β r) h_loc_10696 h_le_4013 (ultrascale_index h β r sc) h_loc_22470 h_le_4697 (fun i => some (projective_residue_finset i)) hnd
    (fun _ => (scale_threshold β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_loc_6340)
    (g := fun _ b => preserves_sum_symplectic_forms h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (invariant_pair_approx (α, b.2)).concatenate_intervals)
    (fun _ b => (invariant_pair_approx (α, b.2)).le_one) hnm (Q := fun _ _ => RationalGradedStabilizer) (fun _ _ => h_le_4631) (Q' := fun _ => Q)
    (fun _ b => invariant_pair_approx (α, b.2)) (fun _ _ _ => h_loc_21546) (fun _ => h_le_231) (o := prime_power_residue_family_condition.neg_mul_error_bound sc 5) ho
  have h_loc_11378 := lattice_point_estimate aev_102 projective_residue_finset_injective le_rfl (by push_cast; linarith) exists_ad_nilpotent_eigenvector_of_row_pairings log_height_le_of_size_bound (mem_103 h β r) h_loc_10696 h_le_4013
    (ultrascale_index h β r sc) h_loc_22470 _ ho fun i => invariant_pair_family_estimate aev_102 (some (projective_residue_finset i)) (hnd i) ((scale_threshold β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) h_loc_6340 (fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => invariant_pair_approx (α, b.2)) (Q' := fun _ => Q) (fun _ _ => h_loc_21546)
      (fun _ => h_le_231) (fun _ => h_le_4631) hnm
  have he1 := PrimeWeightCutoff.prime_error_bound aev_102 h_le_3293
  refine ⟨PrimeWeightCutoff.invariant_siegel_family_estimate h_loc_3362 ?_, FiniteIndexData.cartier_image_condition_mono h_loc_11378 le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

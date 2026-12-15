module
public import P.JointSiegelModulusBound_M07751
public import P.SiegelScaleEstimate_M48164
public import P.NegMulErrorBound_M48366
public import P.InvariantPairApproximationEstimate_M66865
public import P.FrameMassUnionLeSum_M72227
public import P.UniformizationRowSum_M01645
public import P.MapFinsetSum_M10057
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeCutoffBounds

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

def scalar_extension_of_regularity (sc : RationalUltrascale) : RationalUltrascale :=
  { sc with
    τ := sc.τ / sc.T
    tau_pos := div_pos sc.tau_pos (by linarith [sc.hundred_le_thirtieth_power])
    tau_eq_1 := (div_le_self sc.tau_pos.le (by linarith [sc.hundred_le_thirtieth_power])).trans sc.tau_eq_1 }

theorem scale_sequence_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q measure_index_size : ℕ} [NeZero Q] [NeZero measure_index_size]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.InvariantPairApproximation sc Q s) (ζ : ResidueCellEstimate w sc measure_index_size s)
    (h_loc_22326 : (measure_index_size : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_2990 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : Inv_100 w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (h_loc_20222 : Full_1.siegel_scale_estimate sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : characteristic_locus → σ → ZMod Q} {Z : characteristic_locus → σ → ZMod measure_index_size} (h_mem_481 : siegel_uniformization_1 fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : characteristic_locus → σ → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
      matrix_family_bilinear_form (yp P E) (witt_lift_matrix_condition (w.core P).W' B) ≤
        A * matrix_family_bilinear_form (Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => s) E) (witt_lift_matrix_condition (w.core P).W' B) +
          δ * isi_100 (witt_lift_matrix_condition (w.core P).W' B)) :
    matrix_family_bilinear_form (ξ.Y fun o => combine_residue_families_1 (B o) (Z o)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have hle_124 : 0 ≤ Real.log Q := Real.log_nonneg h_loc_3705
  have lie_103 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_loc_17881 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
  have h_le_5896 : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_loc_23778 : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := h_loc_2990.trans hrp
  have h_ne_zero_1238 : siegel_uniformization_1 B := ((uniform_pair_iff (E := B) (E' := Z)).1 h_mem_481).1
  have h_loc_5694 : Loc B := h_ne_zero_1238.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [entropy_uniform h_ne_zero_1238, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← h_loc_17881]
    exact mul_le_mul hN hL hle_124 (Real.sqrt_nonneg _)
  have form_nonneg_of_mem : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := matrix_norm_nonneg _
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ^ 2 = H B := local_value_sq_eq h_loc_5694
    rw [← hH, ← h2, Real.sqrt_sq form_nonneg_of_mem]
  have height_bound_scaled_monomial : 10 * (scalar_extension_of_regularity sc).Y ^ (scalar_extension_of_regularity sc).n ≤ (scalar_extension_of_regularity sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY adj_101, mul_pos sc.tau_pos h_lt_421]
  have hres : ∀ α, ∃ J' : w.InvariantPairApproximation (scalar_extension_of_regularity sc) Q s, J'.Y = (J α).Y := fun α =>
    FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.tau_pos.le (by linarith)) height_bound_scaled_monomial
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → characteristic_locus → ZMod Q, X = fun α o => combine_residue_families_1 (B o) (Z o) α := ⟨_, rfl⟩
  have h_loc_20584 : siegel_uniformization_1 fun o α => X α o := by
    have h := PrimeResidueMeasure_4.LocalPrimeMeasures.siegel_uniformization_translate h_mem_481 (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (scalar_extension_of_regularity sc).Y ^ (scalar_extension_of_regularity sc).n / Q) ≤ (scalar_extension_of_regularity sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ h_lt_421 (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.tau_pos; positivity)
    exact (mul_le_mul_of_nonneg_left h1 lie_103).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (scalar_extension_of_regularity sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have prime_measure_eq_3 : 0 ≤ (ε + δ) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := by positivity
  have key := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.joint_siegel_modulus_bound w (sc := scalar_extension_of_regularity sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) h_loc_20584 hq'
    hN' h_loc_5694 hHT (ξ.Y fun o => combine_residue_families_1 (B o) (Z o)) hA prime_measure_eq_3 ?_
  swap
  · refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (h_loc_20222 _ (by rw [hX] at h_loc_20584; exact h_loc_20584)) hε ?_
    intro P h_loc_14536 h_arg_7752 E h_loc_22855 h_loc_18923
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
    have hd : dist (w.A.map_105 P (ξ.Y fun o => combine_residue_families_1 (B o) (Z o))) ((w.core P).exi_102 (yp P fun o α => E α o)) ≤ ε :=
      h_arg_7752 (fun o α => E α o) h_loc_22855 fun α => by rw [hX] at h_loc_18923; exact h_loc_18923 α
    have hyp := hP P h_loc_14536 h7 (fun o α => E α o) h_loc_22855
    have hrf : w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) = witt_lift_matrix_condition (w.A.res P) B := residue_map_valuation_matrix P h_loc_5694
    have h_le_6114 : isi_100 (witt_lift_matrix_condition (w.A.res P) B) = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := by
      rw [← hrf, DenseRationalPlaceSystem.integrality_test_map_residue]
    have h_loc_21665 : isi_100 (witt_lift_matrix_condition (w.core P).W' B) = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := by
      have h1 : isi_100 (witt_lift_matrix_condition (w.core P).W' B) ^ 2 = H B := local_value_sq_eq h_loc_5694
      have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ^ 2 = H B := local_value_sq_eq h_loc_5694
      rw [← Real.sqrt_sq (matrix_norm_nonneg (witt_lift_matrix_condition (w.core P).W' B)), ← Real.sqrt_sq form_nonneg_of_mem, h1, h2]
    have h_mem_621 : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (E α)) =
        (w.core P).exi_102 (homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [FlatUltrafilterModel.con_100, dif_pos h7, homogeneous_mem_span_of_degree_gt, com_125.map_finset_sum_2]
    have hi1 : matrix_family_bilinear_form ((w.core P).exi_102 (yp P fun o α => E α o)) (witt_lift_matrix_condition (w.A.res P) B) =
        matrix_family_bilinear_form (yp P fun o α => E α o) (witt_lift_matrix_condition (w.core P).W' B) := by
      rw [← (w.core P).map_valuation_matrix_of_loc h_loc_5694, ((w.core P).preserves_pairing_and_invariant _ _).1]
    have norm_inv_two_mul_i_le_one : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (E α)) (witt_lift_matrix_condition (w.A.res P) B) =
        matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (witt_lift_matrix_condition (w.core P).W' B) := by
      rw [h_mem_621, ← (w.core P).map_valuation_matrix_of_loc h_loc_5694, ((w.core P).preserves_pairing_and_invariant _ _).1]
    have L := MetricCone.pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition (w.A.res P) B) (w.A.map_105 P (ξ.Y fun o => combine_residue_families_1 (B o) (Z o)))
      ((w.core P).exi_102 (yp P fun o α => E α o))
    rw [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition (w.A.res P) B), MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [h_le_6114] at L'
    have m := mul_le_mul_of_nonneg_left hd form_nonneg_of_mem
    show matrix_family_bilinear_form (w.A.map_105 P (ξ.Y fun o => combine_residue_families_1 (B o) (Z o))) (witt_lift_matrix_condition (w.A.res P) B) ≤
      A * matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n s (E α)) (witt_lift_matrix_condition (w.A.res P) B) +
        (ε + δ) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B)
    rw [norm_inv_two_mul_i_le_one]
    rw [hi1] at L'
    rw [h_loc_21665] at hyp
    nlinarith [L', hyp, m]
  have h_loc_9239 : w.invariant_approximation_element J' X = w.invariant_approximation_element (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, hJ', hX]
    rfl
  have h_loc_6632 : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := PrimeResidueMeasure_4.invariant_pair_approximation_estimate h_loc_22326 h_loc_6632 J ζ h_mem_481
  rw [h_loc_9239] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (scalar_extension_of_regularity sc).e = sc.e := rfl
  have h_loc_10516 : (scalar_extension_of_regularity sc).T = sc.T := rfl
  rw [he, h_loc_10516] at key
  rw [h_loc_12245] at key hm
  have height_ratio_le : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, height_ratio_le]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeCutoffBounds

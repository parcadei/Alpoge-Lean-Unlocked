module
public import P.FiniteMeasureScaleBounds_M03453
public import P.TransformRootCertificateCoordinates_M48431
public import P.InvariantPairEstimate_M07945
public import P.InvariantPairFamilyEstimate_M15877
public import P.SeparatedScaleBounds_M23067
public import P.WeightedFibreEstimateAdd_M03614
public import P.ConcatenatedPointUpperBound_M46345
public import P.SumCharacterUniformSections_M78542

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.FiniteFieldMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

private theorem nonnegative_family_bound_smul_1 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound n b) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem four_le_large_scale_root {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem le_scale_root_of_pow_le {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem scale_root_eq_smaller_root_sq {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem scale_error_le_tenth {sc : RationalUltrascale} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 / 10 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlo_156 : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo_156
  rw [prime_power_residue_family_condition.neg_mul_error_bound, Real.rpow_neg adj_101.le]
  linarith

def finite_measure_condition_18 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q h_loc_22155 Q₂ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero h_loc_22155] [NeZero Q₂],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q₂ ≤ h_loc_22155 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer ≤ US → h_arg_10194 ≤ Real.log h_loc_22155 → Real.log h_loc_22155 ≤ US →
    ∀ (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_loc_22155 (ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q₂) (B : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q),
      siegel_uniformization_1 (fun o => (B₂ o, B o)) →
      dist ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
              (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
              (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) J)).Y B)
        ((complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
              (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
              (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) J₂)).Y (fun o => combine_residue_families_1 (B₂ o) (B o))) ≤ C * prime_power_residue_family_condition.neg_mul_error_bound sc 5

theorem finite_log_estimate_1 : finite_measure_condition_18 := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q h_loc_22155 Q₂ _ _ _ _ hN hR h_le_4957 h_arg_6469 h_loc_13687 h_loc_969 hlo height_linear_forms_le h_loc_19705 h_loc_6345
    J J₂ v B₂ B hB
  have hT := hR.env.exists_small_power_specialization
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) continuous_matrix_eq_2
  have adj_101 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_le_1065 := four_le_large_scale_root continuous_matrix_eq_2
  have hε := scale_error_le_tenth continuous_matrix_eq_2
  clear continuous_matrix_eq_2
  have hss := scale_root_eq_smaller_root_sq adj_101.le
  have h_le_3767 : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.weight_coordinate_le_theta
  have h_loc_22141 : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := le_scale_root_of_pow_le h_le_3767 hR.env.power_le_tensor_height
  have h_loc_5812 : (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have h_le_2297 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.beta_condition]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.beta_le_one_twentieth]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact h_le_2297.trans (Nat.le_ceil _)
  have hr1 : (coordinates_of_weight_operator β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.weight_coordinate_le_theta.trans h_loc_22141
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right h_le_1065 (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + coordinates_of_weight_operator β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.step_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := le_trans pol_110 sc.cubic_splitting_bound
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) hR.env.power_bound
  have hh : 0 < h := hN.h_pos
  have h_le_4907 : 0 < sc.τ := sc.tau_pos
  have h_le_2889 : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.prime_estimate_identity hh.le
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hR.env.cubic_splitting_bound
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_loc_1114 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have h_loc_20916 : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h_le_3732 (one_le_pow₀ pol_110))) h_loc_969
  have h_mem_426 : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) pol_110
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) h_le_2889
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff adj_101.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left h_loc_969 (by positivity)
  have h_loc_12477 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have h_mem_2499 : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ pol_110 (by norm_num : 2 ≠ 0)) ha).trans h_loc_13687
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, adj_101.le⟩)).trans h_mem_2499
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ adj_101]
    exact h_loc_12477
  have h_le_7513 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := h_loc_12477.trans (mul_le_mul_of_nonneg_left h_loc_20916 h_le_4907.le)
  have h_loc_10252 : Real.log RationalGradedStabilizer ≤ sc.T ^ ((1 : ℝ) / 1000) := height_linear_forms_le.trans hR.small_scale_le
  have h_le_2764 : Real.log h_loc_22155 ≤ sc.T ^ ((1 : ℝ) / 1000) := h_loc_6345.trans hR.small_scale_le
  have hfac : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)])) (one_le_pow₀ pol_110)
  have h_le_4437 : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) h_le_4957)).trans h_loc_10252
  have h_le_7035 : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) h_arg_6469)).trans h_le_2764
  have neg_three_quarters_lt_im := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (coordinates_of_weight_operator β r)
  have h3 : 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ RationalGradedStabilizer := by
    have hp : (0 : ℝ) ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ coordinates_of_weight_operator β r * (((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ coordinates_of_weight_operator β r * (((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right neg_three_quarters_lt_im hp
      _ = 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ RationalGradedStabilizer := h_le_4957
  have h_loc_23510 : 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ h_loc_22155 := by
    have hp : (0 : ℝ) ≤ ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ coordinates_of_weight_operator β r * (((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ coordinates_of_weight_operator β r * (((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right neg_three_quarters_lt_im hp
      _ = 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ h_loc_22155 := h_arg_6469
  have wed_100 : ∀ u : ℤ, some (projective_residue_finset v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = projective_residue_finset v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [projective_residue_finset]
  have hst : ∀ α : AdmissibleScale Φ β r, com_125.nonnegative_function_family_bound sc.n (reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => WeightCutoffMeasure.reindexed_family_nonnegative hN hR.r_le _ _
  have hg : ∀ (α : AdmissibleScale Φ β r) (m : ℕ) (μ : ℝ), reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => WeightCutoffMeasure.reindexed_weight_le_one hN _ _ m μ
  have h_loc_3362 := complex_period_condition.invariant_approximation_of_modular_divisibility (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => h_loc_22155)
    (Q' := fun _ => Q₂) (g := fun α : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (projective_residue_finset v)) wed_100 (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => h_loc_23510) (fun _ => h_le_7513) (fun _ => h_le_2764) hM
  have hyS := complex_period_condition.invariant_approximation_of_modular_divisibility (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => RationalGradedStabilizer)
    (Q' := fun _ => Q) (g := fun α : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (projective_residue_finset v)) wed_100 (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => h_loc_12477) (fun _ => h_loc_10252) hM
  have h_loc_7795 := complex_period_condition.PrimeConfiguration.invariant_pair_family_estimate (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => h_loc_22155)
    (Q' := fun _ => Q₂) (g := fun α : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (projective_residue_finset v)) wed_100 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => h_loc_23510) (fun _ => h_le_7513) (fun _ => h_le_2764) hM
  have h_loc_5047 := complex_period_condition.PrimeConfiguration.invariant_pair_family_estimate (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => RationalGradedStabilizer)
    (Q' := fun _ => Q) (g := fun α : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (projective_residue_finset v)) wed_100 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => h_loc_12477) (fun _ => h_loc_10252) hM
  have h_le_3649 : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_loc_16713 := cartier_image_condition_mono h_loc_7795 le_rfl h_le_3649 le_rfl
  have h_loc_7986 := cartier_image_condition_mono h_loc_5047 le_rfl h_le_3649 le_rfl
  have h_loc_11378 : FiniteIndexData.cartier_image_condition (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q₂) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
      (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_loc_16713 X hX
    simp only [Inv_100.smul] at h
    rwa [one_smul] at h
  have hyR : FiniteIndexData.cartier_image_condition (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
      (complex_period_condition.invariant_family_of_approximations (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_loc_7986 X hX
    simp only [Inv_100.smul] at h
    rwa [one_smul] at h
  have height_bihomogeneous_le : ∀ φ, sign_order_condition_1 sc.n (complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0)
      (fun α : AdmissibleScale Φ β r => reindex_root_certificate.preserves_sum_symplectic_forms h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => nonnegative_family_bound_smul_1 (hst (φ, i)) _
  have key := ResidueCardinality_1.large_modulus_family_bound (σ := AdmissibleScale Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self h_le_4907.le pol_110) hM (fun _ => hq) (fun _ => h_le_4437)
    (fun _ => h_mem_426) (fun _ => h_le_7035) hΛ hε (by positivity) ((div_le_one adj_101).2 pol_110)
    h_loc_11378 hyR h_loc_3362 hyS (fun P E E' h_loc_108 => PrimeMeasure_1.sign_order_uniform_pair_bound P sc.n _ height_bihomogeneous_le h_loc_108 _) hB
  have he1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_8337 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.FiniteFieldMeasures

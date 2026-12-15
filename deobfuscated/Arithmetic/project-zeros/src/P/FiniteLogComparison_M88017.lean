module
public import P.FiniteMeasureScaleBounds_M03453
public import P.BoundedParameterSetAtZero_M54249
public import P.PairingPerturbationBound_M26606
public import P.FrameMassUnionLeSum_M72227
public import P.FinitePolynomialSystemEstimate_M11007
public import P.AnalyticBoundOfCoeffVanishing_M70885
public import P.AbsoluteValueExtensionEstimate_M09147
public import P.Measure_ZMod_M01534
public import P.FiniteLogMeasureBound_M77284
public import P.ScaledBoxComparison_M28342
public import P.ErrorBoundNonneg_M43662

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def finite_family_condition_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer → Real.log RationalGradedStabilizer + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
        ∀ (v : Fin 3) (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            isi_100 ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ^ 2 - C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ matrix_family_bilinear_form (((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z) ⊞₂ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')) ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem finite_log_comparison : finite_family_condition_7 := by
  obtain ⟨extension_set_of_finset, hL⟩ := LocalPrimeMeasures.finite_log_measure_bound
  obtain ⟨cS, coordinate_sublattice_2, hS⟩ := LocalPrimeMeasures.finite_polynomial_system_estimate
  obtain ⟨cN, analytic_matrix_data, h_loc_4948⟩ := LocalPrimeMeasures.analytic_bound_of_coeff_vanishing
  obtain ⟨coordinate_transform, finite_size_condition_1, hB⟩ := LocalPrimeMeasures.absolute_value_extension_estimate
  refine ⟨max (max extension_set_of_finset cS) (max (max cN coordinate_transform) 2000),
    max 10 (|analytic_matrix_data| + 14 * Real.sqrt |finite_size_condition_1| + 3 * Real.sqrt |finite_size_condition_1| * |coordinate_sublattice_2|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ hN hR h_le_4957 hq₁ hQ hY hl₁ hl₂ h_arg_239 h_arg_13924 h_arg_56 h_arg_2746
    J ζ hζ v B' Z hU
  have h_loc_8440 := hR.mono ((le_max_left extension_set_of_finset cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right extension_set_of_finset cS).trans (le_max_left _ _))
  have h_mem_710 := hR.mono ((le_max_left cN coordinate_transform).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_loc_13832 := hR.mono ((le_max_right cN coordinate_transform).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_loc_23053 : 2000 ≤ max (max extension_set_of_finset cS) (max (max cN coordinate_transform) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |analytic_matrix_data| + 14 * Real.sqrt |finite_size_condition_1| + 3 * Real.sqrt |finite_size_condition_1| * |coordinate_sublattice_2| with hK
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  have aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hR.env.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_5587 : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.step_bound
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.small_scale_le
  have h_le_4642 : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ pol_110 (le_trans (by norm_num) h_loc_23053)) hR.env.cubic_splitting_bound
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_le_4642
  have h_loc_14488 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  have hf : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ pol_110)
  have h_lt_421 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_11523 : (0 : ℝ) < measure_index_size := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne measure_index_size)
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) h_le_4957
  have h_le_8333 : Real.log RationalGradedStabilizer ≤ US := by linarith
  have h_le_4437 : Real.log Q ≤ US := (Real.log_le_log h_lt_421 h_loc_18063).trans h_le_8333
  obtain ⟨Q₂, h_loc_22155, Q₃, i₁, i₂, i₃, hQ₂, h_arg_6469, h_arg_5942, h_arg_11281, h_loc_19705, h_le_2764, h_arg_6870, ⟨J₂⟩, ⟨finite_index_family_1⟩⟩ :=
    hL hN h_loc_8440 h_le_4957 hl₁ hl₂ h_arg_2746
  obtain ⟨A, hAU⟩ := LocalPrimeMeasures.scaled_box_comparison (Q₂ := Q₂) B' Z hU
  have h_loc_4401 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have h_loc_20665 : (0 : ℝ) < h_loc_22155 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h_loc_22155)
  have h_loc_8257 : (Q₂ : ℝ) ≤ h_loc_22155 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) h_arg_6469
  have h_le_7012 : Real.log h_loc_22155 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_7112 : 0 ≤ Real.log h_loc_22155 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h_loc_22155))
  have h_loc_15614 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log h_loc_4401 h_loc_8257).trans h_le_7012
  have h_le_733 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := h_arg_6870.trans hUS
  have h_le_8379 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with h_loc_13171
  have h_loc_6123 : (10 : ℝ) ≤ C := le_max_left _ _
  have h_lt_1099 : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow pol_110 (by linarith)
  have h_loc_3091 : (measure_index_size : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_lt_1099) hQ
  have h_loc_11725 : M ≤ sc.T ^ C := h_le_5587.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by linarith))
  have h_le_1710 : M * measure_index_size ≤ Q := le_trans (mul_le_mul_of_nonneg_right h_loc_11725 (Nat.cast_nonneg _)) hQ
  have h_le_2761 := LocalPrimeMeasures.finite_scale_measure_estimate h_loc_23053 hN hR
  have h_loc_5865 := LocalPrimeMeasures.admissible_scale_modulus_estimate aev_102 hN.one_le_rank h_le_2761 h_le_5587 J₂ finite_index_family_1 ζ hζ h_arg_11281 h_le_733 h_arg_5942 h_le_7012 h_loc_15614 hq₁
    h_le_8379 h_loc_3091 h_le_1710 v A B' Z hAU
  have h_loc_24376 := hS hN hRS h_le_4957 h_arg_6469 hY hQ₂ hl₁ h_le_8333 h_loc_19705 h_le_2764 J J₂ v A B' Z hAU
  have h_loc_4955 := h_loc_4948 hN h_mem_710 h_le_4957 h_arg_6469 hY hQ₂ hl₁ h_le_8333 h_loc_19705 h_le_2764 J J₂ v A B' Z hAU
  have h_le_2249 := hB hN h_loc_13832 h_arg_6469 h_loc_19705 h_le_2764 h_le_4437 h_arg_239 h_arg_2746 J₂ ζ hζ v A B' Z hAU
  have hSp := LocalPrimeMeasures.split (change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100))
    (change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)) (change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
    A B' Z hAU
  have hC := LocalPrimeMeasures.pairing_perturbation_bound _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have integral_polynomial_hypothesis_of_aux_conditions := LocalPrimeMeasures.error_bound_nonneg sc 5
  have hκ₁ : int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * Real.log h_loc_22155) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    refine LocalPrimeMeasures.lex_error_le_residue_bound aev_102 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add adj_101]
      exact (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul h_le_5587 h_le_7012 h_le_7112 (by positivity)).trans e
  have hτ₂ : M * measure_index_size / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ h_lt_421]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add adj_101]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by linarith)
    calc M * measure_index_size ≤ sc.T ^ (1 / 1000 : ℝ) * measure_index_size := mul_le_mul_of_nonneg_right h_le_5587 (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * measure_index_size := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * measure_index_size) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : int_to_lex_product (M * measure_index_size / Q) (M * Real.log h_loc_22155) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    refine LocalPrimeMeasures.lex_error_le_residue_bound aev_102 (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add adj_101]
      exact (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul h_le_5587 h_le_7012 h_le_7112 (by positivity)).trans e
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; have := hN.one_le_rank; omega
    exact_mod_cast this
  have h_loc_4956 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := div_le_self integral_polynomial_hypothesis_of_aux_conditions h_le_5827
  have h_le_1171 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (LocalPrimeMeasures.first_error_le_fifth sc) (Real.sqrt_nonneg _)
  have t1 : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt M ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_1171 (by norm_num)
  have t2 : 8 * int_to_lex_product (sc.T ^ (-3 : ℝ)) (M * Real.log h_loc_22155) ≤ 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have matrix_submodule_bound_combined : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 / (scale_threshold β r : ℝ) ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_loc_4956 (by norm_num)
  have integral_base_of_positive_level : 2 * int_to_lex_product (M * measure_index_size / Q) (M * Real.log h_loc_22155) ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have h_loc_23814 : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt M + 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 =
      2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Real.sqrt M + 12 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by ring
  have hδ := h_loc_5865.trans ((add_le_add (add_le_add (add_le_add t1 t2) matrix_submodule_bound_combined) integral_base_of_positive_level).trans h_loc_23814.le)
  have hA := LocalPrimeMeasures.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) adj_101.le first_period_eq h_le_2249.1
  have hX := LocalPrimeMeasures.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) adj_101.le first_period_eq h_le_2249.2.1
  have hF := LocalPrimeMeasures.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) adj_101.le first_period_eq h_le_2249.2.2
  have hP := (ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.uniformization_weighted_bound ((change_box_modulus (some (projective_residue_finset v)) Q₂ (Inv_100.wei_100 fun x => (J₂ x).toEquivariantApproximation.toInv_100)).Y A)
    ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')).trans
    (add_le_add le_rfl (ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.uniformization_weighted_bound ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z)
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')))
  have hε := h_loc_24376.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self coordinate_sublattice_2) integral_polynomial_hypothesis_of_aux_conditions)
    (Real.sqrt_nonneg M))
  have hfin := LocalPrimeMeasures.height_le_of_sum_bounds hC h_loc_4955 (matrix_norm_nonneg _) hA (matrix_norm_nonneg _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) integral_polynomial_hypothesis_of_aux_conditions (LocalPrimeMeasures.fifth_error_le_sixth_sq sc) first_period_eq (ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteMeasureSum_3.sqrt_nat_cast_le _)
  have hKC : K * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M ≤ C * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) first_period_eq
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

module

public import P.FiniteMeasureScaleBounds_M03453
public import P.PairedDistanceSqBound_M53109
public import P.SqRpowEqRpowTwoMul_M25223
public import P.WittComplexityBoundMono_M99308
public import P.LatticePointZeroOne_M61340
public import P.NegMulErrorBoundMono_M95025
public import P.ErrorBoundNonneg_M43662
public import P.HeightLeOfSumBounds_M99637
public import P.CombineResidueCoordinatesSpec_M58629
import P.BoundedParameterSetOfLoc_M68071
import P.PrimePowerLiftConditionReindex_M74183
import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularCountingMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_log_scale_condition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁] [NeZero measure_index_size] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (AdmissibleScale Φ β r) : ℝ) →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * measure_index_size ≤ q₁ →
    sc.T ^ C * measure_index_size ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_arg_10194 ≤ Real.log RationalGradedStabilizer →
    Real.log RationalGradedStabilizer + Real.log h + 40 * Real.log sc.T ≤ US → Real.log RationalGradedStabilizer ≤ US → 2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log measure_index_size → h_arg_10194 ≤ Real.log Q → Real.log q₁ ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
      ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
        ∀ (B' : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) (Z : characteristic_locus → ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => measure_index_size),
          siegel_uniformization_1 (fun o => (B' o, Z o)) →
            dist ((change_siegel_modulus h Q R₀ (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
                witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
              ((change_siegel_modulus h measure_index_size R₀ (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
              C * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))

theorem finite_log_scale_condition_holds : finite_log_scale_condition := by
  obtain ⟨c₁, C₁, hL⟩ := finite_log_estimate_9
  obtain ⟨c₂, C₂, hI⟩ := ResidueLogThreshold.residue_uniformity
  obtain ⟨c₃, h_loc_21996⟩ := FiniteSetMeasure_5.exists_stabilizer_scale_exponent
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ R₀ hN hR hM1 h_le_4957 hq₁ h_ne_zero_107 hτ h_loc_10252 h_arg_7785 h_mem_2519
    exc_100 h_le_2976 h_loc_4327 h_le_4437 h_loc_12021 hR₀ h_arg_8060 J ζ hζ B' Z h_mem_481
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  have hE := hR.env
  have h_loc_434 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_434
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hR1 := FiniteMeasureScaleBounds.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have h_le_389 := FiniteMeasureScaleBounds.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_le_1050 := FiniteMeasureScaleBounds.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_loc_538 : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * measure_index_size ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le pol_110 hC') (Nat.cast_nonneg _)) h_ne_zero_107
  have h_le_4995 : C₁ ≤ K := le_max_left _ _
  have h_le_7262 : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_mem_1607 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hlo_101 : ∀ k, 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k := fun k => PrimeResidueMeasure_4.LocalPrimeMeasures.error_bound_nonneg sc k
  have h₀ : ∀ v : Fin 3, dist ((change_box_modulus (some (projective_residue_finset v)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)).Y
        (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
      ((change_box_modulus (some (projective_residue_finset v)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100)).Y Z ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
      |C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 h_le_4957 hq₁ (h_loc_538 C₁ h_le_4995) hτ h_loc_10252 h_arg_7785 h_le_2976 h_loc_4327 h_le_4437 h_loc_12021 J ζ hζ v B' Z h_mem_481).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hlo_101 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN h_le_389 h_le_4957 (h_loc_538 C₂ h_le_7262) h_loc_4327 hτ h_loc_10252 h_mem_2519 exc_100 h_le_4437 hR₀ h_arg_8060 J B' Z h_mem_481).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (hlo_101 7)) first_period_eq)
  have h_le_4853 : Real.log q₁ ≤ US := by
    have a1 := hR.hundred_le_u_of_scale_separation
    have a2 := hR.log_margin_le
    have a3 := Real.log_nonneg pol_110
    have le_one_sub_inv_mul : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg adj_101.le _
    linarith only [h_loc_12021, a1, a2, a3, le_one_sub_inv_mul]
  have hIR := h_loc_21996 (Q := Q) (measure_index_size := measure_index_size) hN h_le_1050 h_mem_2519 h_le_4853 hR₀ J ζ hζ
  have h_loc_2794 : sc.T ≤ h := by
    have a1 := hE.cubic_splitting_bound
    exact le_trans (le_self_pow₀ pol_110 (by omega)) a1
  have log_height_linear_family : 0 < h := lt_of_lt_of_le adj_101 h_loc_2794
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by
    have := hN.one_le_rank
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  have h_loc_21011 : 0 < scale_by_seven_fifths h * scale_threshold β r := by
    unfold scale_by_seven_fifths
    positivity
  set t : ℝ≥0 := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) with h_arg_6956
  have ht : 0 < t := Real.toNNReal_pos.mpr h_loc_21011
  have h_le_6537 : (t : ℝ) = scale_by_seven_fifths h * scale_threshold β r := Real.coe_toNNReal _ h_loc_21011.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [h_le_6537]
    unfold scale_by_seven_fifths
    nlinarith only [h_le_5827, log_height_linear_family, h_loc_2794]
  have hc := prime_power_residue_family_condition.lattice_coefficient_estimate (k := 3) (by norm_num) projective_residue_finset_injective lattice_point_zero_one ht
    (fun i => change_box_modulus (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
    (fun i => change_box_modulus (some (projective_residue_finset i)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100))
    (fun p => combine_residue_families_1 p.1 p.2) BlockNormalForm.combine_residue_coordinates_spec
    (mul_nonneg (mul_nonneg (abs_nonneg _) (hlo_101 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hlo_101 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) h_mem_481 h₀ h₁
  have h_loc_25077 := ResidueMeasures.neg_mul_error_bound_mono_1 pol_110 (show 6 ≤ 8 by norm_num)
  have h_loc_23358 := ResidueMeasures.neg_mul_error_bound_mono_1 pol_110 (show 5 ≤ 6 by norm_num)
  have h_loc_1351 := ResidueMeasures.neg_mul_error_bound_mono_1 pol_110 (show 5 ≤ 8 by norm_num)
  have matrix_submodule_eq : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_7844 : Real.sqrt (prime_power_residue_family_condition.neg_mul_error_bound sc 7) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_23392 : Real.sqrt (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_add adj_101, Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have mem_base_of_mem_dvr_localizations : 1 / (t : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := (one_div_le_one_div_of_le adj_101 htT).trans matrix_submodule_eq
  have h_loc_5448 : siegel_uniformization_1 B' := (uniform_pair_iff.1 h_mem_481).1
  have hf : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := coordinates_of_weight_operator β r)
    have b : (1 : ℝ) ≤ coordinates_of_weight_operator β r + 1 := by
      have := (Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ coordinates_of_weight_operator β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ pol_110)
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_loc_18063 : (Q : ℝ) ≤ RationalGradedStabilizer := le_trans (le_mul_of_one_le_left h_ne_zero_368.le hf) h_le_4957
  have h_le_8127 : Real.log Q ≤ Real.log RationalGradedStabilizer := Real.log_le_log h_ne_zero_368 h_loc_18063
  have h_loc_9729 : (Fintype.card (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (AdmissibleScale Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := com_125.entropy_le_log_card_of_loc h_loc_5448.1
    rw [h_loc_9729, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_loc_16020 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [local_value_sq_eq h_loc_5448.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ first_period_eq)
    have := Real.log_nonneg (show (1 : ℝ) ≤ RationalGradedStabilizer from le_trans (by exact_mod_cast NeZero.one_le) h_loc_18063)
    linarith only [h_le_8127, exc_100, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul first_period_eq]
      exact (le_abs_self _).trans (Real.abs_le_sqrt h_loc_16020)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le h_mem_1607 hv1
    linarith only [a, b]
  have h_le_5248 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') + 1 := by
    unfold Ari_102.MetricCone.isi_100
    positivity
  have hA : |C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M := by
    have ite_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M := le_mul_of_one_le_right (hlo_101 6) h_mem_1607
    linarith only [ite_101, h_loc_23358, mem_base_of_mem_dvr_localizations]
  have height_bound_prod : (|C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 1 / (t : ℝ)) *
      (isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (hlo_101 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA h_loc_12245 h_le_5248 p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt first_period_eq]
  have h_loc_24654 : Real.sqrt ((|C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 1 / (t : ℝ)) *
      (isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * prime_power_residue_family_condition.neg_mul_error_bound sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt height_bound_prod
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_23392 (by positivity)
  have he1 : Real.sqrt (|C₂| * prime_power_residue_family_condition.neg_mul_error_bound sc 7 * M) ≤ Real.sqrt |C₂| * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * prime_power_residue_family_condition.neg_mul_error_bound sc 7) (mul_nonneg (abs_nonneg _) (hlo_101 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_7844 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 6 * Real.sqrt M ≤ |C₁| * prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_25077 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have parameter_product_le_degree_1 : prime_power_residue_family_condition.neg_mul_error_bound sc 8 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 8 * Real.sqrt M := le_mul_of_one_le_right (hlo_101 8) h_mem_1607
  have h_le_5319 : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have polynomial_height_condition_holds_8 := mul_le_mul_of_nonneg_right h_le_5319 (mul_nonneg (hlo_101 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, h_loc_24654, h_loc_1351, h_loc_25077, mem_base_of_mem_dvr_localizations, parameter_product_le_degree_1, polynomial_height_condition_holds_8]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularCountingMeasure

module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.SqRpowEqRpowTwoMul_M15472
public import P.ResidueCellEstimateComparison_M73642
public import P.LocalSizeAddLe_M30703
public import P.ExistsSiegelUniformizationExtension_M85948
import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedMultiplierOfCellBounds_M26407
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.ExistsUniformTraceBound_M30734
import P.FinsetSumCharacterCongr_M50030
import P.ObservableRelationPrimePowerZeroOne_M31879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueIntegration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem negative_power_error_bound_1 {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (height_cons_one_le_sum : 0 ≤ v) (lie_103 : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (wed_100 : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have h_loc_16341 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h_loc_4145 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_loc_16341 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_loc_16341
  have h_loc_8836 : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add adj_101]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_15595 : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num]
    rw [← Real.rpow_add adj_101, ← Real.rpow_add adj_101]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have exc_101 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow pol_110 (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_loc_21124 : 1 / T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
  have h_loc_86 : N ≤ P + 1 := by nlinarith
  have h_le_2415 : 0 ≤ P * e := by positivity
  have h_le_7254 : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right h_loc_4145 he0) h_loc_8836
  have abv_100 : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right h_loc_4145 h_le_2415) h_loc_15595
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right h_loc_86 he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have h_le_6415 : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have exi_115 : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) height_cons_one_le_sum
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem modulus_divisor_weight_estimate : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, modular_divisibility_data_condition_1 sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.InvariantPairApproximation sc Q b) → Nonempty (w.InvariantPairApproximation sc Q₂ b) → (∃ ζ' : ResidueCellEstimate w sc q' b, ResidueMomentBounds ζ') →
    ∀ {h_loc_3898 : ResidueCellEstimate w sc q b}, ResidueMomentBounds h_loc_3898 → ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X →
      isi_100 ((global_bound_of_projective_image θ h_loc_3898.toInv_100).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ h_ne_zero_1175 _hdvd hq' hQ h_loc_21966 hQ₂ h_le_3885 ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ h_loc_3898 h_mem_1387 X hX
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', h_le_7374⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.exists_siegel_uniformization_extension (Θ := ZMod q') X hX
  have h_loc_11809 : siegel_uniformization_1 (exi_114 X X') := h_le_7374
  obtain ⟨Z, int_109⟩ : ∃ Z : characteristic_locus → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_loc_3364 : siegel_uniformization_1 (exi_114 Z X') := by
    convert siegel_uniformization_1.siegel_uniformization_add_right_function h_loc_11809 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [int_109]
    funext o
    simp [sub_eq_add_neg]
  have h_loc_8499 : siegel_uniformization_1 Z := h_loc_3364.exists_level_three_translate
  have h_loc_6201 : siegel_uniformization_1 X' := h_loc_3364.snd
  have h_loc_17367 : Ari_102.PrimeLocalAnalysis.Indep Z X' := h_loc_3364.alg_100
  have h_loc_3905 : Ari_102.PrimeLocalAnalysis.Indep X X' := h_loc_11809.alg_100
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [int_109]
  have h_loc_20222 : valuation_of_directional_difference Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [valuation_of_directional_difference, int_109]
  have h_loc_10235 : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)).trans hq'
  have h_loc_1783 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)).trans hQ
  have h_ne_zero_1227 : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_loc_6201.H, ZMod.card]
    exact (Real.log_le_log h_ne_zero_1227 (h_loc_10235.trans h_loc_1783)).trans h_loc_21966
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : bou_100 X (h_loc_3898.Y X) := h_loc_3898.fix X hX
  have h_linIndep_9 : bou_100 Z (h_loc_3898.Y Z) := h_loc_3898.fix Z h_loc_8499
  have h_loc_661 : bou_100 X' (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := (box_cone_and_is_closed_of_bounded_parameters X').1.smul θ _ (bounded_parameter_set_of_loc h_loc_6201.1)
  have hfst : ∀ {Γ Δ : Type} (E : characteristic_locus → Γ) (E' : characteristic_locus → Δ), observable_relation E (exi_114 E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : characteristic_locus → Γ) (E' : characteristic_locus → Δ), observable_relation E' (exi_114 E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have h_loc_22521 : admissible_parameter (h_loc_3898.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') :=
    bou_100.parameter_condition_of_local ((box_cone_and_is_closed_of_bounded_parameters (exi_114 X X')).1.box _ (hfX.mono (hfst X X')) _ (h_loc_661.mono (hsnd X X'))) h_loc_11809.1
  have h_loc_22823 : admissible_parameter (h_loc_3898.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') :=
    bou_100.parameter_condition_of_local ((box_cone_and_is_closed_of_bounded_parameters (exi_114 Z X')).1.box _ (h_linIndep_9.mono (hfst Z X')) _ (h_loc_661.mono (hsnd Z X'))) h_loc_3364.1
  have h1 := invariant_pair_modulus_estimate (ζ := h_loc_3898) (θ := θ) h_ne_zero_1175 hθ hQ h_loc_21966 hT J hQ₂ h_le_3885 J₂ h_mem_1387 h_loc_6201.1 h_loc_6201 hH h_loc_8499 h_loc_17367
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [h_loc_20222] at h1
  have h_subset_83 : mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') =
      mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X) := by
    rw [binary_sum_comm, scaled_projection_difference h_loc_6201 h_loc_3905.symm hfX le_rfl, tsub_self, MetricCone.nnreal_zero_smul, binary_sum_comm, MetricCone.box_zero_eq_top]
  have h_loc_5869 : mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') =
      mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z) := by
    rw [binary_sum_comm, scaled_projection_difference h_loc_6201 h_loc_17367.symm h_linIndep_9 le_rfl, tsub_self, MetricCone.nnreal_zero_smul, binary_sum_comm, MetricCone.box_zero_eq_top]
  have exists_normalized_moment_derivative : dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) ≤ neg_mul_error_bound sc 2 := by
    have h := dist_local_mean_le h_loc_22521 h_loc_22823 θ
    rw [h_subset_83, h_loc_5869] at h
    exact h.trans h1
  have hfu : bou_100 Z (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) := bounded_parameter_transform h_loc_8499.1 h_linIndep_9 θ
  have hcell := residue_cell_estimate_comparison (ζ := h_loc_3898) (ζ' := ζ') hq' hQ h_loc_21966 hT J h_mem_1387 hζ' h_loc_3364
  rw [hXZ] at hcell
  have hind : matrix_family_bilinear_form (ζ'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) =
      matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) :=
    PrimeAverages.pairing_add_of_indep h_loc_17367.symm (mem_polar_cone_of_eq_zero w.A.prod (ζ'.mean X' h_loc_6201)) (ζ'.fix X' h_loc_6201)
      (bounded_parameter_set_of_loc h_loc_8499.1) hfu
  have height_bound_scaled_monomial := pairing_box_add_of_opposite (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) (h_loc_3898.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
  rw [matrix_family_pairing_comm _ (h_loc_3898.Y X), matrix_family_pairing_comm _ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z), matrix_family_pairing_comm _ (h_loc_3898.Y X ⊞₂ _)] at height_bound_scaled_monomial
  have rat_norm_inv_two_le_one := pairing_mixed_sub_le (h_loc_3898.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (ζ'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
    (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) 0
  rw [bilinear_form_zero_right, bilinear_form_zero_right] at rat_norm_inv_two_le_one
  have h_le_8425 : 0 ≤ dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) 0 := dist_nonneg
  have par_101 := mul_le_mul_of_nonneg_right hcell h_le_8425
  have h2 : matrix_family_bilinear_form (h_loc_3898.Y X) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) ≤
      neg_mul_error_bound sc 2 * dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hfw : bou_100 X (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) := bounded_parameter_transform hX.1 hfX θ
  have h_loc_15377 : admissible_parameter (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) := bou_100.parameter_condition_of_local hfw hX.1
  have hpc := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 (h_loc_3898.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction)
  have exists_norm_reduction : matrix_family_bilinear_form (h_loc_3898.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) =
      isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) ^ 2 := by
    rw [signed_indicator_eq_and_abs hB hfX θ]
    exact hpc.2.1
  have pri_108 : B.exi_106 w.A.toNormalizedMeasureAction ⊞₂ B.top w.A.toNormalizedMeasureAction = 0 := by
    rw [binary_sum_comm]
    exact FilteredNilpotentGenerators.adj_100 B
  have hp : HomogeneousEliminationData (B.exi_106 w.A.toNormalizedMeasureAction) (B.top w.A.toNormalizedMeasureAction) (h_loc_3898.Y X) := by
    have h := PrimeIndexedMeasures.elimination_of_disjoint (W := w.A.toNormalizedMeasureAction) (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (HomogeneousEliminationData.opposite_translations_cancel pri_108 hp 0 θ).2
  rw [zero_add, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at hsplit
  have h_le_8312 : 0 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) :=
    bilinear_form_nonneg_of_equivariant equivariant_valuation_assignment valuation_matrix_le_self hX h_loc_15377
  have h3 : isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) ^ 2 ≤ matrix_family_bilinear_form (h_loc_3898.Y X) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) := by
    have hb := pairing_box_add_of_opposite (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) (h_loc_3898.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction)
      (θ • B.top w.A.toNormalizedMeasureAction)
    rw [hsplit, matrix_family_pairing_comm _ (h_loc_3898.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction), exists_norm_reduction, matrix_family_pairing_comm _ (θ • B.top w.A.toNormalizedMeasureAction),
      bilinear_form_smul_left, FilteredNilpotentGenerators.Is.top (W := w.A.toNormalizedMeasureAction) hB, matrix_family_pairing_comm _ (h_loc_3898.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg h_le_8312]
  have hq3 := pairing_mixed_sub_le (h_loc_3898.Y X) 0 (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z))
  rw [bilinear_form_zero_left, bilinear_form_zero_left] at hq3
  have h_loc_16003 : dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) 0 ≤
      dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) +
        dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) 0 := by
    linarith [dist_triangle (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) 0,
      dist_comm (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y Z)) (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X))]
  have lie_103 : 0 ≤ dist (h_loc_3898.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) 0 := dist_nonneg
  have thr_100 := mul_le_mul_of_nonneg_left exists_normalized_moment_derivative lie_103
  have h_le_1907 := mul_le_mul_of_nonneg_left (add_le_add_left exists_normalized_moment_derivative (dist (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) 0)) he0
  have h_loc_9908 := mul_le_mul_of_nonneg_left h_loc_16003 he0
  have wed_100 : isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) ^ 2 ≤
      neg_mul_error_bound sc 2 * (isi_100 (mat_100 w.A.toNormalizedMeasureAction θ (h_loc_3898.Y X)) + neg_mul_error_bound sc 2) + isi_100 (h_loc_3898.Y X) * neg_mul_error_bound sc 2 := by
    show dist _ 0 ^ 2 ≤ neg_mul_error_bound sc 2 * (dist _ 0 + neg_mul_error_bound sc 2) + dist (h_loc_3898.Y X) 0 * neg_mul_error_bound sc 2
    change isi_100 _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, h_mem_2286⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.exists_siegel_uniformization_extension (Θ := ZMod Q) X hX
  have hg := (ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.IntegrableFunctions_9.profile_comparison_self_le_1 J (siegel_uniformization_1.snd (h_mem_2286 : siegel_uniformization_1 (exi_114 X Y₀)))).trans hT.2.1
  have hN : isi_100 (h_loc_3898.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (h_mem_1387.norm_sq_eq_step_sum X hX)).2
    linarith
  exact negative_power_error_bound_1 hT.1 (matrix_norm_nonneg _) (matrix_norm_nonneg _) hN wed_100

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueIntegration

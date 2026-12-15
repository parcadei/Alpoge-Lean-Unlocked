module
public import P.FiniteMeasureScaleBounds_M03453
public import P.ExistsIndependentSubsetRankBound_M26152
public import P.PlaceParameterEstimate_M22294
public import P.DoublePairParityEstimate_M56549
public import P.CartierImageOfWeightedFiber_M35879
public import P.OperatorCoordinateWeightLeOne_M99673

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_measure_condition_12 : Prop :=
  ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ} {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 1 ≤ h →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → 1 ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ → scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    cartier_image_condition (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (R₀ / (scale_by_seven_fifths h * scale_threshold β r) + C * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112 + 1))
      ((∑ l, (operator_coordinate_weight β r l : ℝ)) * D + C * scale_by_seven_fifths h * scale_threshold β r * (coordinates_of_weight_operator β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (scale_by_seven_fifths h * scale_threshold β r) + C * (coordinates_of_weight_operator β r + 1) ^ 2 * S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle)
      (C * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112 + 1 / (scale_by_seven_fifths h * scale_threshold β r)))

theorem finite_set_measure_estimate : finite_measure_condition_12 := by
  obtain ⟨ChainMatrixConditions, hCf⟩ := LogSum.double_pair_parity_estimate
  refine ⟨10 ^ 40 * (|ChainMatrixConditions| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z R₀ hnum _ h_le_3732 s _ _
    h_loc_2028 hlq coordinate_height_bound_one hR₀ _ hS₁ h_mem_2232 hlo_118 h_le_1001
  have h_loc_23576 : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|ChainMatrixConditions| + 1) := by linarith [abs_nonneg ChainMatrixConditions]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|ChainMatrixConditions| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.one_le_rank
  have h_le_6257 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_loc_3724 : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) := Nat.cast_nonneg _
  have h_le_2977 : (2 : ℝ) ≤ (scale_threshold β r : ℝ) := by unfold scale_threshold; push_cast; linarith
  have ha : 7 / 5 ≤ scale_by_seven_fifths h := by unfold scale_by_seven_fifths; linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by
    have := mul_le_mul ha h_le_2977 (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ scale_by_seven_fifths h * (scale_threshold β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) : ℝ≥0) : ℝ) = scale_by_seven_fifths h * (scale_threshold β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have h_loc_16547 : (1 : ℝ≥0) ≤ Real.toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using mem_base_of_mem_dvr_localizations
  have hδ1 := h_loc_2028.inv_le_one_1
  have h_loc_6710 := h_loc_2028.power_lower_bound
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) h_loc_2028.inv_scale_le
  have h_le_6312 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_le_3579 : 0 ≤ Real.log base_point_free_affine_embedding_principle := Real.log_nonneg (by linarith [h_loc_2028.bound_refl])
  have lie_103 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have h_ne_zero_861 := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have h_loc_24386 : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg h_ne_zero_861 h_le_6312
  have hB1 : 1 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_ne_zero_699 : 0 ≤ ∑ l, (operator_coordinate_weight β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, exists_norm_reduction, hσ1, h_loc_10511, h_mem_1920, hRS, h_loc_16342, h_le_986, h_loc_16296⟩ := FiniteMeasureUnions.separated_scale_estimate_1 h_loc_23576 h_le_2977 h_loc_3724 lie_103 coordinate_height_bound_one hlo_118 h_ne_zero_699
    (FiniteMeasureUnions.coordinate_weight_le_add_one β r) h_loc_2028 hS₁ h_mem_2232
  have h_le_1680 := FiniteMeasureSums_2.weight_index_dimension_bound (β := β) h_loc_2028 hw1 exists_norm_reduction s.rat
  have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (q : ℝ)) ≤
      Real.sqrt (((coordinates_of_weight_operator β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (AdmissibleScale Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (coordinates_of_weight_operator β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (coordinates_of_weight_operator β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have h_loc_25007 : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg lie_103 (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) h_loc_25007)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg lie_103 (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1))
    linarith
  have h_loc_1720 := fun i : Fin 3 =>
    FiniteTypeMeasure.place_parameter_estimate h_loc_2028 (some (projective_residue_finset i)) q' hr1 hσ1 h_loc_10511 hH h_mem_1920 hRS h_loc_16342 h_le_986 h_le_1680
  by_cases hX : ∃ X₀ : characteristic_locus → ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q'), siegel_uniformization_1 X₀
  swap
  · intro X h_loc_20584
    exact absurd ⟨X, h_loc_20584⟩ hX
  obtain ⟨X₀, h_le_5730⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨dou_100, hz, hfin, hDz, hdist, h_loc_11649⟩ := FiniteIndexData.cartier_family_bound (k := 3) (by norm_num) projective_residue_finset_injective h_loc_16547
    (R₀ := R₀) h_loc_1720 (by
      rw [htc]
      linarith [FiniteMeasureUnions.scaled_radius_bound (R := R) mem_base_of_mem_dvr_localizations h_loc_23576 h_loc_3724 hX1 hB1 h_le_1001 hδ1 (by linarith) h_loc_16296 hR₀]) X₀ h_le_5730
  have hcp : lattice_point_condition projective_residue_finset ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [projective_residue_finset]⟩
  have blo_104 : 0 ≤ scale_by_seven_fifths h * (scale_threshold β r : ℝ) * (10 ^ 40 * (|ChainMatrixConditions| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((coordinates_of_weight_operator β r : ℝ) + 1) +
      10 ^ 40 * (|ChainMatrixConditions| + 1) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have h_loc_688 : (2 : ℝ) ≤ R₀ := by linarith
  have h_le_3519 : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w projective_residue_finset_injective dou_100 R₀ hz hfin (by norm_num) h_le_3519 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [projective_residue_finset]) (fun v => by fin_cases v <;> simp [projective_residue_finset])
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = scale_by_seven_fifths h * (scale_threshold β r : ℝ) * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * ν +
      (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112 + 6 * hle_112)) + 4 := ⟨_, rfl⟩
  have h_loc_5653 : 0 ≤ ν := le_trans (by unfold specialized_height_data; split_ifs; exacts [dist_nonneg, le_rfl]) s.exists_uniform_weight_power_bound
  have hnz : ∀ v, dist (dou_100 v) 0 ≤ M := by
    intro v
    have h1 : dist (dou_100 v) (_ • (change_box_modulus (β := β) (some (projective_residue_finset v)) q' (admissible_scale_preimage_shear (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := MetricCone.measure_lower_bound (Real.toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ))) 0
      ((change_box_modulus (β := β) (some (projective_residue_finset v)) q' (admissible_scale_preimage_shear (β := β) s.y)).Y X₀)
    rw [MetricCone.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have abv_100 : specialized_height_data (change_box_modulus (β := β) (some (projective_residue_finset v)) q' (admissible_scale_preimage_shear (β := β) s.y)) =
        dist ((change_box_modulus (β := β) (some (projective_residue_finset v)) q' (admissible_scale_preimage_shear (β := β) s.y)).Y X₀) 0 := siegel_value_eq_of_uniformization _ X₀ h_le_5730
    have h3 : specialized_height_data (change_box_modulus (β := β) (some (projective_residue_finset v)) q' (admissible_scale_preimage_shear (β := β) s.y)) ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * ν :=
      (FiniteMeasureUnions.height_change_box_modulus hr1 _ q' _).trans ((FiniteMeasureSums_2.shear_height_data (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.exists_uniform_weight_power_bound (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (dou_100 v)
      ((Real.toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ))) • (change_box_modulus (β := β) (some (projective_residue_finset v)) q' (admissible_scale_preimage_shear (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [abv_100] at h5
    rw [h_arg_5284]
    linarith
  have first_period_eq : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have h_loc_15685 : ∑ v, isi_100 (dou_100 v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => isi_100 (dou_100 v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (dou_100 v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have h_le_3563 : 0 ≤ ∑ v, isi_100 (dou_100 v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_loc_22387 := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (dou_100 v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at h_loc_22387
  have h_le_4220 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have exponential_coordinates : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have h_le_5419 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have matrix_polynomial_data_1 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have h_loc_21703 : 0 ≤ S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle := mul_nonneg (by positivity) h_le_3579
  have key := FiniteMeasureUnions.chain_matrix_error_bound (t := scale_by_seven_fifths h * (scale_threshold β r : ℝ)) (r' := (coordinates_of_weight_operator β r : ℝ))
    (filtration_degree_additivity := (∑ l, (operator_coordinate_weight β r l : ℝ)) * D) (RationalMatrixFamilyBounds := S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle) (by norm_num) mem_base_of_mem_dvr_localizations le_rfl hB1
    (Real.sq_sqrt (by linarith)) h_loc_5653 h_le_1001 hδ1 h_loc_688 h_loc_21703 h_le_4220 exponential_coordinates h_le_5419 matrix_polynomial_data_1 h_le_3563 first_period_eq h_arg_5284.le h_loc_15685
    (by linarith) hF
  have commute_adjoin_of_commute_pow : change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y) = FiniteIndexData.has_100 projective_residue_finset_injective (0, 1)
      (Real.toNNReal (scale_by_seven_fifths h * (scale_threshold β r : ℝ))) R₀ (fun i => change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y)) :=
    rfl
  rw [commute_adjoin_of_commute_pow]
  have hc := h_loc_11649 (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have h_loc_490 : 0 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o := mul_nonneg (by linarith) h_le_1001
  have h1t : 0 ≤ 1 / (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) := by positivity
  refine cartier_image_condition_mono hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) mem_base_of_mem_dvr_localizations
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|ChainMatrixConditions| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112 + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) = 10 * (1 / (scale_by_seven_fifths h * (scale_threshold β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|ChainMatrixConditions| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112 + 1 / (scale_by_seven_fifths h * (scale_threshold β r : ℝ)) by linarith)
    linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

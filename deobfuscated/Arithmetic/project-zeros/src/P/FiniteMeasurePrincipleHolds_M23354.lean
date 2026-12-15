module
public import P.FiniteSetMeasureEstimate_M86189
public import P.FiniteFamilyMeasureEstimate_M45669
public import P.FinitePartitionMeasureEstimate_M32498
public import P.FiniteResidueMeasureEstimate_M64761
public import P.LatticePointZeroOne_M61340

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_measure_principle : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ} {R₀ : ℕ} {Θ h_arg_10194 US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    FiniteScaleParameters h η β r k₀ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → 1 ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ → scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ coordinates_of_weight_operator β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (cartier_image_condition (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (R₀ / (scale_by_seven_fifths h * scale_threshold β r) + C₁ * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112 + 1))
      ((∑ l, (operator_coordinate_weight β r l : ℝ)) * D + C₁ * scale_by_seven_fifths h * scale_threshold β r * (coordinates_of_weight_operator β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (scale_by_seven_fifths h * scale_threshold β r) + C₁ * (coordinates_of_weight_operator β r + 1) ^ 2 * S₁ ^ 6 * Real.log base_point_free_affine_embedding_principle)
      (C₁ * (Real.sqrt (coordinates_of_weight_operator β r + 1) * o + hle_112 + 1 / (scale_by_seven_fifths h * scale_threshold β r)))) ∧
    dist_le_of_observable_family_close (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) S 2 (2 / (scale_by_seven_fifths h * scale_threshold β r)) ∧
    (prime_power_residue_family_condition.siegel_scale_bounds sc (fun x : AdmissibleScale Φ β r => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η)
      (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * coordinates_of_weight_operator β r)
      (δ + C₂ * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C₂ * hle_112)) ∧
    (h_arg_10194 ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.InvariantPairApproximation sc q ((h_loc_23096 α).concatenate_intervals h η),
      SquareCornerBounds s.y (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc q' ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η),
        SquareCornerBounds (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (Inv_100.wei_100 fun x => (J' x).toEquivariantApproximation.toInv_100)
          ((C₃ * ε + C₃ * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C₃ * hle_112) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) + C₃ * (Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + hle_112) + 1 / (scale_by_seven_fifths h * scale_threshold β r) + prime_power_residue_family_condition.neg_mul_error_bound sc 7))) ∧
    (∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₂ ((root_enumeration_of_admissible_scale (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
      Le combine_residue_families_1 (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (Inv_100.wei_100 fun x => (ζ x).toInv_100)
        ((8 * δ₁ + C₄ * prime_power_residue_family_condition.neg_mul_error_bound sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C₄ * hle_112 +
          C₄ * (coordinates_of_weight_operator β r + 1) * (e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (AdmissibleScale Φ β r))))

theorem finite_measure_principle_holds : finite_measure_principle := by
  obtain ⟨C₁, h₁⟩ := finite_set_measure_estimate
  obtain ⟨c₂, C₂, h₂⟩ := finite_family_measure_estimate_1
  obtain ⟨c₃, C₃, h₃⟩ := finite_partition_measure_estimate
  obtain ⟨c₄, C₄, h₄⟩ := finite_residue_measure_estimate_1
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z R₀ Θ h_arg_10194 US zc q₂ _ ε
    hN hT s hq h_loc_2425 h_loc_2635 hz coordinate_height_bound_one hR₀ h_arg_14022 hS₁ hD hlo_118 hS1 h_le_8075 double_le_scaled_pow bounded_integral_weighted_coeff hq₂ h_mem_728 h_loc_16225 h_loc_2808
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ coordinates_of_weight_operator β r + 1 := by positivity
  have ha : 0 ≤ scale_by_seven_fifths h * scale_threshold β r := by
    have := hN.h_pos
    unfold scale_by_seven_fifths
    positivity
  have key : ∀ is_valuation_admissible : ℝ, is_valuation_admissible ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ is_valuation_admissible ≤ (q' : ℝ) ∧ scale_by_seven_fifths h * scale_threshold β r * (is_valuation_admissible * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) +
          is_valuation_admissible * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        is_valuation_admissible * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ := by
    intro is_valuation_admissible h_loc_17455
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_17455 hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_loc_17455 (Nat.cast_nonneg (scale_threshold β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le pol_110 h_loc_17455) h_loc_2425, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_17455 (Real.sqrt_nonneg (coordinates_of_weight_operator β r + 1)))
      (by linarith [h_le_8075.offset_nonneg] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_loc_5968 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) h_le_8075.env.cubic_splitting_bound
  have hlo_110 : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ pol_110 (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have h_loc_2574 : 4 ^ coordinates_of_weight_operator β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT h_loc_5968 s hq k₁.1 h_loc_2635 hz coordinate_height_bound_one k₁.2.1 h_arg_14022 k₁.2.2 hD hlo_118 h_le_8075.offset_nonneg,
    analytic_bounds_change_modulus hN.h_pos hN.one_le_rank R₀ _ h_loc_16225,
    h₂ hN hT s hq k₂.1 h_loc_2635 hz coordinate_height_bound_one k₂.2.1 h_arg_14022 k₂.2.2 hD (h_le_8075.mono (le_max_left _ _)) double_le_scaled_pow,
    fun h_le_7207 h_loc_4191 => h₃ (ε := ε) hN hT s hq k₃.1 h_loc_2635 hz h_le_7207 coordinate_height_bound_one k₃.2.1 h_arg_14022 k₃.2.2 hD
      (h_le_8075.mono (le_trans (le_max_left _ _) (le_max_right _ _))) h_loc_4191,
    h₄ hN hT s hq k₄.1 h_loc_2635 hz coordinate_height_bound_one k₄.2.1 h_arg_14022 k₄.2.2 hD
      (h_le_8075.mono (le_trans (le_max_right _ _) (le_max_right _ _))) bounded_integral_weighted_coeff h_loc_2574 h_mem_728 h_loc_16225 h_loc_2808⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

module

public import P.FiniteMeasureScaleBounds_M03453
public import P.FiniteConfigurationPrinciple_M72140
public import P.RootCertificateAffineRelations_M94009
public import P.OperatorCoordinateWeightLeOne_M08405
public import P.CoordinateWeightLeAddOne_M70341
public import P.DistFinsetSumLe_M63105
public import P.InvariantFamilyComparison_M94936
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UniformizationOfBijectiveAction_M14048
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CombineResidueCoordinatesBijective_M33401
public import P.UpInjective_M45275
public import P.ModularScaleEstimate_M22621
public import P.NegMulErrorBoundMono_M95025
public import P.OperatorCoordinateWeightLeOne_M47915
public import P.LatticePointZeroOne_M61340
public import P.FiniteIndexBoundsMono_M22007
public import P.ScaleRootAffineRelationSystem_M49854
public import P.LexProductLe_M51957

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel}

def finite_measure_condition_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z : ℝ} {R₀ : ℕ} {Θ h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ s : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FiniteIndexData.SeparatedScaleBounds base_point_free_affine_embedding_principle S₁ hle_112 → Real.log q ≤ z → 1 ≤ z →
    scale_by_seven_fifths h * scale_threshold β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (coordinates_of_weight_operator β r + 1) ≤ S₁ → scale_threshold β r * (coordinates_of_weight_operator β r + 1) ^ 2 * D ≤ base_point_free_affine_embedding_principle / 10 ^ 10 →
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    prime_power_residue_family_condition.siegel_scale_bounds sc (fun x : AdmissibleScale Φ β r => (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η)
      (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * coordinates_of_weight_operator β r)
      (δ + C * prime_power_residue_family_condition.neg_mul_error_bound sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (coordinates_of_weight_operator β r + 1) * o + C * hle_112)

theorem finite_family_measure_estimate_1 : finite_measure_condition_7 := by
  obtain ⟨pre_100, h_arg_621, hI⟩ := finite_configuration_principle
  obtain ⟨nat_matrix_to_real, h_le_663⟩ := FiniteMeasure_2.finite_measure_scale_estimate
  obtain ⟨C1, h_lt_602, h_loc_22492⟩ := FiniteMeasure_2.box_compatibility_estimate
  refine ⟨pre_100 + nat_matrix_to_real + 4000, 100 + 10 * |h_arg_621| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e base_point_free_affine_embedding_principle S₁ hle_112 z R₀ Θ h_arg_10194 US zc
    hN hT s hlo_172 h_loc_2425 h_loc_4634 hqz hz hR₀ h_arg_14022 hS₁ hD h_le_8075 hU
  unfold prime_power_residue_family_condition.siegel_scale_bounds
  intro Q _ hQq h_loc_8283 J
  rcases isEmpty_or_nonempty (AdmissibleScale Φ β r) with hE | hNe
  · refine FiniteIndexData.family_le_mono (ResidueMeasures.combine_residue_le_zero _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := h_le_8075.env
  have hlo_156 : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := hlo_156.trans hT.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  clear hlo_156
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_8849 : 4000 ≤ pre_100 + nat_matrix_to_real + 4000 := by omega
  have h_loc_24024 := abs_nonneg h_arg_621
  have h_loc_3885 : h_arg_621 ≤ 100 + 10 * |h_arg_621| + 20 * C1 := by have := le_abs_self h_arg_621; linarith
  have h_le_5271 : C1 ≤ 100 + 10 * |h_arg_621| + 20 * C1 := by linarith
  have h_le_5207 : (20 : ℝ) ≤ 100 + 10 * |h_arg_621| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.one_le_rank
  have hrr' : r ≤ coordinates_of_weight_operator β r := by
    have hβ := hN.beta_condition
    have hβ' := hN.beta_le_one_twentieth
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold coordinates_of_weight_operator
    exact_mod_cast this
  have h_le_5806 : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans h_le_8075.weight_coordinate_le_theta
  have theta_pow_le_scale_1 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans env.power_le_tensor_height
  have h_le_1071 : (scale_threshold β r : ℝ) ≤ 3 * Θ := by
    unfold scale_threshold
    push_cast
    have h1 : (coordinates_of_weight_operator β r : ℝ) ≤ Θ := h_le_8075.weight_coordinate_le_theta
    have h2 : (r : ℝ) ≤ coordinates_of_weight_operator β r := by exact_mod_cast hrr'
    linarith
  have h_le_6378 : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, h_loc_22210]
    · nlinarith only [h3, theta_pow_le_scale_1]
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  have h_loc_3495 : (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (coordinates_of_weight_operator β r : ℝ) + 2 * r = scale_threshold β r := by unfold scale_threshold; push_cast; ring
    push_cast
    linarith
  have h_loc_2794 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans env.cubic_splitting_bound
  have log_height_linear_family : 0 < h := hN.h_pos
  have h_lt_942 : 0 < scale_by_seven_fifths h * scale_threshold β r := by unfold scale_by_seven_fifths; positivity
  have h_loc_16679 : sc.T ^ 2 ≤ scale_by_seven_fifths h * scale_threshold β r := by
    unfold scale_by_seven_fifths
    nlinarith only [h_loc_2794, mul_le_mul_of_nonneg_left h_le_5827 log_height_linear_family.le, log_height_linear_family]
  have h_le_4924 : sc.T ≤ scale_by_seven_fifths h * scale_threshold β r := by nlinarith only [h_loc_16679, pol_110]
  have hlo_101 : ∀ k, 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k := fun k => by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hcard : (Fintype.card (AdmissibleScale Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (coordinates_of_weight_operator β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have h_le_7870 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt h_le_7870
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_loc_17032 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_le_8075.card_le.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_loc_10578 : 0 ≤ U := by
    have := h_le_8075.hundred_le_u_of_scale_separation
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := h_le_8075.log_margin_le; linarith
  have h_le_3691 : h_arg_10194 ≤ lo := h_le_8075.threshold_le_lo
  obtain ⟨summand_witt_lift, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have h_le_1633 : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (h_le_1633 x₀)
  have h_loc_5093 : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * coordinates_of_weight_operator β r := by
    rw [hxm]
    have := (h_loc_8283 summand_witt_lift).2
    linarith only [this, mul_nonneg (sub_nonneg.2 h_le_5207) h_loc_3903]
  obtain ⟨Q₀, RationalGradedStabilizer, h_ne_zero_814, h_loc_5008, h_loc_1970, h_arg_9779, h_arg_11723, h_arg_3773, h_arg_13818⟩ :=
    FiniteMeasure_2.modular_scale_estimate_1 h_le_8849 hN h_le_8075 hqz hz hM1 h_loc_5093
  have : NeZero Q₀ := ⟨h_ne_zero_814.ne'⟩
  have : NeZero RationalGradedStabilizer := ⟨h_loc_5008.ne'⟩
  have integral_base_eq : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ pol_110
  have h_le_7523 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_ne_zero_1227 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_loc_3225 : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have h_loc_3174 : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1633 x) (by positivity)).trans h_loc_1970
  have h_loc_20828 : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left h_le_7523 h_ne_zero_1227.le).trans (hQq x)
  have h_loc_47 : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [h_loc_3174 x, h_loc_3225 x, integral_base_eq]
  have h_loc_1881 : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (h_loc_20828 x₀).trans (h_loc_47 x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]
    have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
    have h_loc_10309 : (1 : ℝ) ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le h_loc_10309 h_ne_zero_1243
  have h_lt_460 : (0 : ℝ) < Q₀ := by exact_mod_cast h_ne_zero_814
  have h_loc_22651 : (Q₀ : ℝ) ≤ RationalGradedStabilizer := by nlinarith only [h_arg_11723, hfac, h_lt_460]
  have h_le_8335 : lo ≤ Real.log Q₀ := (h_loc_8283 x₀).1.trans (Real.log_le_log (h_loc_3225 x₀) (h_loc_47 x₀))
  have h_le_4631 : Real.log Q₀ ≤ Real.log RationalGradedStabilizer := Real.log_le_log h_lt_460 h_loc_22651
  have h_le_8366 : lo ≤ Real.log RationalGradedStabilizer := h_le_8335.trans h_le_4631
  have h_le_8322 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast h_ne_zero_814)
  have h_le_1508 : 0 ≤ Real.log RationalGradedStabilizer := h_le_8322.trans h_le_4631
  have height_bound_prod : ∀ N : ℕ, Real.log (∏ _x : AdmissibleScale Φ β r, (N : ℝ)) =
      Fintype.card (AdmissibleScale Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_le_6150 : Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [height_bound_prod]
    calc (Fintype.card (AdmissibleScale Φ β r) : ℝ) * Real.log RationalGradedStabilizer
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul h_le_8075.card_le (h_arg_13818.trans hUT) h_le_1508 (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_19303 : Real.log (∏ _x : AdmissibleScale Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [height_bound_prod, height_bound_prod]
    have h2 : Real.log Q₀ + Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (AdmissibleScale Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (AdmissibleScale Φ β r) * Real.log RationalGradedStabilizer
        = (Fintype.card (AdmissibleScale Φ β r) : ℝ) * (Real.log Q₀ + Real.log RationalGradedStabilizer) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul h_le_8075.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_18293 : (3 : ℝ) ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ hlo_172
    have neg_three_quarters_lt_im : (3 : ℝ) ^ coordinates_of_weight_operator β r ≤ 4 ^ coordinates_of_weight_operator β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right neg_three_quarters_lt_im hr0) h_ne_zero_1227.le) h_le_7523
            (by positivity) (by positivity)
      _ = 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have h_loc_10449 : ∀ α, (h_loc_23096 α).AffineRelationSystem r k₀ (integer_threshold η) := fun α =>
    ResidueMeasures.affine_relation_of_le hr1 (FiniteWeights_7.scale_root_affine_relation_system hN _) (s.le_mul_successive_sub α) (s.bound_eq α)
  let unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation sc RationalGradedStabilizer ((h_loc_23096 α).concatenate_intervals h η) := fun α =>
    Classical.choice ((h_le_8075.exists_uniform_prime_thresholds (h_loc_23096 α) (h_loc_10449 α)).1 RationalGradedStabilizer (h_le_3691.trans h_le_8366) (h_arg_13818.trans hUS))
  let J₀ : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q₀ ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).concatenate_intervals h η) := fun x =>
    Classical.choice ((h_le_8075.exists_uniform_prime_thresholds _ (threshold_affine_relation hN (h_loc_10449 x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (h_le_3691.trans h_le_8335) ((h_le_4631.trans h_arg_13818).trans hUS))
  have prime_bound_le : 0 ≤ δ := h_le_8075.delta_nonneg_1
  have hA := s.abv (fun _ => RationalGradedStabilizer) (fun _ => h_arg_3773) (fun _ => ⟨h_le_8366, h_arg_13818⟩) unit_scale_pair_approx
  have hW := FiniteRealMeasure.invariant_box_estimate_1 (β := β) (mul_nonneg prime_bound_le (Real.sqrt_nonneg _)) hA
  have h_loc_7804 := FiniteIndexData.le_smul hW (scale_threshold β r : ℝ≥0)
  have hMod := FiniteMeasure_2.invariant_pair_scale_bound (S := sc.T ^ (1 / 2 : ℝ)) hT unit_scale_pair_approx h_loc_17032 (h_arg_13818.trans hUT)
    (by rw [← height_bound_prod]; exact h_le_6150)
  have h_loc_16333 := FiniteIndexData.analytic_matrix_bounds_smul_1 (scale_threshold β r : ℝ≥0) hMod
  have h_loc_1720 : ∀ i : Fin 3, Le combine_residue_families_1
      (change_box_modulus (β := β) (some (projective_residue_finset i)) Q₀ (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (unit_scale_pair_approx α).toEquivariantApproximation.toInv_100)))
      (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) +
        prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (AdmissibleScale Φ β r)) +
        8 * int_to_lex_product (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro i
    have wed_100 : ∀ u : ℤ, some (projective_residue_finset i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [projective_residue_finset]
    have hE := complex_period_condition.invariant_family_comparison (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => RationalGradedStabilizer)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (projective_residue_finset i)) wed_100 (2 * r : ℝ≥0)
      h_loc_3495 _ _ h_loc_7804 h_loc_16333 h_le_6150 (fun _ => h_loc_1881) (fun _ _ => h_loc_18293) h_loc_19303 h_loc_17032
    have h2 := FiniteIndexData.le_smul hE ((scale_threshold β r : ℝ≥0)⁻¹)
    refine FiniteIndexData.family_le_mono h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((scale_threshold β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((scale_threshold β r : ℝ≥0) : ℝ) := by push_cast; exact h_le_5827
    generalize ((scale_threshold β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have h_mem_2113 : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ h_mem_2113, inv_mul_cancel_left₀ h_mem_2113, mul_assoc X 8,
      inv_mul_cancel_left₀ h_mem_2113]
    have : X⁻¹ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      calc X⁻¹ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (hlo_101 5)
        _ = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := one_mul _
    linarith
  have h_lt_269 : 0 < Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) := Real.toNNReal_pos.mpr h_lt_942
  have trace_bound_of_entry_bounds : ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) = scale_by_seven_fifths h * scale_threshold β r :=
    Real.coe_toNNReal _ h_lt_942.le
  obtain ⟨R₀', h_loc_13880⟩ : ∃ n : ℕ, n = ⌈scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have hne_106 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have h_le_2540 : scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_loc_13880]
    push_cast
    linarith [Nat.le_ceil (scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2)]
  have h_loc_24183 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_loc_13880]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_lt_942.le hne_106)
    have h_loc_7722 : 1 ≤ h * sc.T := by nlinarith only [h_loc_2794, pol_110]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ h_loc_7722 (by omega)).trans env.bound_eq_trans
    have continuous_matrix_eq : 1 ≤ sc.G := by nlinarith only [hG, h_loc_7722]
    have h_loc_21011 : scale_by_seven_fifths h * scale_threshold β r ≤ 7 / 5 * (h * sc.T) := by
      unfold scale_by_seven_fifths
      linarith only [mul_le_mul_of_nonneg_left (h_le_1071.trans h_le_6378) log_height_linear_family.le]
    have h_loc_10516 : sc.T ≤ h * sc.T := by nlinarith only [h_loc_2794, pol_110]
    have hx : 100 ≤ h * sc.T := le_trans h_loc_22210 h_loc_10516
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have h_le_5658 : sc.G ≤ sc.G ^ 2 := by nlinarith only [continuous_matrix_eq]
    have h3 : scale_by_seven_fifths h * scale_threshold β r + 3 ≤ sc.G ^ 2 := by linarith only [h_loc_21011, hG, h_le_5658, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 hne_106
    have differential_eq : 1 ≤ sc.G ^ 2 := le_trans continuous_matrix_eq h_le_5658
    linarith only [hc, h4, differential_eq]
  have h_le_1001 : 0 ≤ o := h_le_8075.offset_nonneg
  have h_le_8225 : 0 ≤ hle_112 := by
    have h1 := h_loc_4634.inv_scale_le
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) h_loc_4634.power_lower_bound)
    linarith
  have h_le_7673 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C1 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112) := by
    have : 0 ≤ C1 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112) := by positivity
    linarith
  have h_loc_14811 : C1 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112) ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C1 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112) := by
    linarith [hlo_101 6]
  have h_loc_19177 : FiniteMeasureScaleBounds nat_matrix_to_real Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 :=
    FiniteMeasureScaleBounds.mono (by omega) (ResidueMeasures.finite_measure_scale_estimate_1 h_le_8075)
  have h_loc_13995 : FiniteMeasureScaleBounds pre_100 Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 :=
    FiniteMeasureScaleBounds.mono (by omega) (ResidueMeasures.finite_measure_scale_estimate_1 h_le_8075)
  have h_loc_5417 := h_le_663 hN h_loc_19177 (h_arg_13818.trans hUS) ((h_le_4631.trans h_arg_13818).trans hUS) unit_scale_pair_approx
  have h_loc_17767 : ∀ i : Fin 3, wit_102
      (change_box_modulus (β := β) (some (projective_residue_finset i)) Q₀ (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (unit_scale_pair_approx α).toEquivariantApproximation.toInv_100)))
      ((R₀' : ℝ) / ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C1 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112)) := by
    intro i
    refine ResidueMeasures.witt_complexity_mono_2 (FiniteTypeMeasure_2.finite_index_bounds_mono (h_loc_5417 i) ?_) h_le_7673
    rw [trace_bound_of_entry_bounds, le_div_iff₀ h_lt_942]
    linarith
  have h_lt_505 : (0 : ℝ) ≤ scale_threshold β r := by positivity
  have hr0 : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by positivity
  have h_loc_14959 : C1 * scale_threshold β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (coordinates_of_weight_operator β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_loc_4634.power_lower_bound
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_5271 h_lt_505) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * scale_threshold β r * (coordinates_of_weight_operator β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have h_loc_1717 := h_loc_22492 (q' := q') s.y hN h_loc_4634 s.rat hqz hz h_loc_14959 hD
  have h_loc_2133 : ∀ i : Fin 3, wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 6 + C1 * (Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * o + hle_112)) := by
    intro i
    refine ResidueMeasures.witt_complexity_mono_2 (FiniteTypeMeasure_2.finite_index_bounds_mono (ScaledFiltrationCompatibility.witt_bound_of_cartier_image (h_loc_1717 i)) ?_) h_loc_14811
    rw [trace_bound_of_entry_bounds, le_div_iff₀ h_lt_942]
    have h_mem_588 : 0 ≤ (100 + 10 * |h_arg_621| + 20 * C1) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_5271 hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (coordinates_of_weight_operator β r + 1) ≤ (100 + 10 * |h_arg_621| + 20 * C1) * X * (coordinates_of_weight_operator β r + 1) +
          (100 + 10 * |h_arg_621| + 20 * C1) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) * (o + 1) by linarith) h_lt_942.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (coordinates_of_weight_operator β r + 1) * (scale_by_seven_fifths h * scale_threshold β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have h_loc_11649 := FiniteIndexData.indexed_action_comparison projective_residue_finset_injective lattice_point_zero_one (by norm_num) h_lt_269 (R := R₀') (R' := R₀)
    (ξ := fun i => change_box_modulus (β := β) (some (projective_residue_finset i)) Q₀ (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 fun α => (unit_scale_pair_approx α).toEquivariantApproximation.toInv_100)))
    (y := fun i => change_box_modulus (β := β) (some (projective_residue_finset i)) q' (admissible_scale_preimage_shear (β := β) s.y)) h_loc_1720 h_loc_17767 h_loc_2133
  have h_le_3867 : sc.T ^ h_arg_621 ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ h_arg_621 ≤ sc.T ^ (100 + 10 * |h_arg_621| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le pol_110 h_loc_3885
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [h_loc_20828 x₀, integral_base_eq, h_ne_zero_1227]
    linarith [h_loc_47 x₀]
  have h_loc_25078 := hI (Q := RationalGradedStabilizer) (Q' := Q₀) (R₀ := R₀') hN h_loc_13995 s.le_mul_successive_sub s.bound_eq s.index_compatibility s.index_eq_1
    h_arg_11723 h_le_3867 (h_le_3691.trans h_le_8366) (h_arg_13818.trans hUS) h_arg_9779 (by linarith) h_le_2540 h_loc_24183 unit_scale_pair_approx J₀
  have hL := FiniteIndexData.action_bound_of_square_error h_loc_11649 h_loc_25078
  have hκ : int_to_lex_product (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    have h1 := ExtendedRiemannHypothesis_1.complex_period_condition.PeriodBounds.lex_product_le pol_110
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    rw [trace_bound_of_entry_bounds]
    refine le_trans ?_ (ResidueMeasures.inv_scale_le_error pol_110)
    rw [div_le_iff₀ h_lt_942, le_inv_mul_iff₀ adj_101]
    nlinarith only [h_loc_16679, h_loc_22210, adj_101]
  have wed_100 : (scale_by_seven_fifths h * scale_threshold β r)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 :=
    (inv_anti₀ adj_101 h_le_4924).trans (ResidueMeasures.inv_scale_le_error pol_110)
  have h_ne_zero_630 : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((coordinates_of_weight_operator β r : ℝ) + 1) := hsq ▸ hs1
  have key := ResidueMeasures.moment_bound_of_distinct (h_arg_621 := h_arg_621) h_ne_zero_630 prime_bound_le (hlo_101 1) (ResidueMeasures.neg_mul_error_bound_mono_1 pol_110 (by norm_num))
    (hlo_101 5) (ResidueMeasures.neg_mul_error_bound_mono_1 pol_110 (by norm_num)) (hlo_101 6) (ResidueMeasures.neg_mul_error_bound_mono_1 pol_110 (by norm_num)) hκ hu
    (inv_nonneg.2 h_lt_942.le) wed_100 (mul_nonneg hN.inv_sq_pos.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((coordinates_of_weight_operator β r : ℝ) + 1)) h_le_1001 h_le_8225 h_lt_602.le
  have hL2 := FiniteIndexData.family_le_mono hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := prime_power_residue_family_condition.comparison_of_bijective_action hT h_loc_17032 (change_siegel_modulus h q' R₀ (admissible_scale_preimage_shear (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (h_le_4631.trans h_arg_13818).trans hUT) J₀ hL2 h_loc_20828 h_loc_3174 J
  refine FiniteIndexData.family_le_mono hfin (le_of_eq ?_)
  ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1

module

public import P.ParameterIdentities_M29847
import P.MeasureCoordinateEstimate_M88110
import P.IntegrableAndPairingEqIntegral_M76341
import P.LocalizedIndicatorWeightSubEq_M07097
import P.EstimateAddLimitLeTranslate_M74262
import P.RankMapEvalEq_M72865
import P.ExistsEqOfMixedMoments_M78848
import P.ResidueWeightEqSucc_M71103
import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.TendstoBilinearForm_M31527
import P.MatrixFamilyPairingComm_M10674
import P.RatioMultiplierMono_M87874
import P.EtaleSolutionProductRatio_M96269

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone MeasureTheory

private theorem bounded_filtration_sum_estimate {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}
    (D : weighted_atlas_transform.Data_1 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : is_bounded_integral_filtration z R) (h_loc_4634 : 1 ≤ D.arithmetic_compatibility_of_three_comparisons) :
    ∑ e ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), (D.model_at_level (e + 1)).matrix_action_weight g z R = D.exi_107.matrix_action_weight g z R + D.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
  set f : ℝ → ℝ := fun a => (D.exi_107.step a).matrix_action_weight g z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 with hf
  have hint : Integrable f :=
    PolynomialIntegrals.integrable_step_sub_indicator_2 D.exi_107 (fun b => b.matrix_action_weight g z R)
      (by
        show (SaturatedSiegelFamilyData.const (⊥ : M.Sub Unit)).matrix_action_weight g z R = 0
        rw [PolynomialIntegrals.const_model_transform_eq hg hz]; exact MeasureDifferentiation.bilinear_bot_left _)
      (by
        show (SaturatedSiegelFamilyData.const (⊤ : M.Sub Unit)).matrix_action_weight g z R = z.mul_volume_ball_le_lintegral_of_circle_average
        rw [PolynomialIntegrals.const_model_transform_eq hg hz]; exact Mri_100.pairing_top_eq _)
  have h_loc_10317 : (1 : ℝ) ≤ D.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h_loc_4634
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (D.arithmetic_compatibility_of_three_comparisons - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.exists_common_coordinate_indexing a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have com_102 : ∀ j, ∫ a in s j, f a = (D.model_at_level (j + 1)).matrix_action_weight g z R - if D.arithmetic_compatibility_of_three_comparisons ≤ j then z.mul_volume_ball_le_lintegral_of_circle_average else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.model_at_level (j + 1)).matrix_action_weight g z R - if D.arithmetic_compatibility_of_three_comparisons ≤ j then z.mul_volume_ball_le_lintegral_of_circle_average else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.exi_107.step a = D.model_at_level (D.exists_common_coordinate_indexing a) from rfl, hidx j a ha]
      by_cases hj : D.arithmetic_compatibility_of_three_comparisons ≤ j
      · have : (D.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.exi_107.step a = D.model_at_level (D.exists_common_coordinate_indexing a) from rfl]
    by_cases hlo : a ≤ -(D.arithmetic_compatibility_of_three_comparisons : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.arithmetic_compatibility_of_three_comparisons < D.exists_common_coordinate_indexing a := by simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing]; omega
      rw [PolynomialIntegrals.model_eq_top_of_large_level D he, PolynomialIntegrals.const_model_transform_eq hg hz, Mri_100.pairing_top_eq,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.arithmetic_compatibility_of_three_comparisons : ℝ) < a
      · have hc : (D.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.exists_common_coordinate_indexing a = 0 := by simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing]; omega
        rw [he, PolynomialIntegrals.model_zero_eq_bot D, PolynomialIntegrals.const_model_transform_eq hg hz, MeasureDifferentiation.bilinear_bot_left,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have nor_101 : ⌈a⌉ ≤ (D.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have h_loc_6635 : (((D.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉).toNat : ℤ) = D.arithmetic_compatibility_of_three_comparisons - ⌈a⌉ := by omega
        have h_loc_17545 : ((((D.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.arithmetic_compatibility_of_three_comparisons - ⌈a⌉ := by exact_mod_cast h_loc_6635
        apply ha (((D.arithmetic_compatibility_of_three_comparisons : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [h_loc_17545]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), s j, f a =
      ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have h_loc_20465 : ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), (if D.arithmetic_compatibility_of_three_comparisons ≤ j then z.mul_volume_ball_le_lintegral_of_circle_average else 0) = D.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have h_loc_3471 : D.exi_107.matrix_action_weight g z R = ∫ a, f a := rfl
  rw [h_loc_3471, ← hU, hsplit, Finset.sum_congr rfl fun j _ => com_102 j, Finset.sum_sub_distrib, h_loc_20465]
  ring

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def exists_integral_lift_of_integer (v : Fin k) (n : ℕ) : ℝ :=
  F.local_pair_relation * (F.E.model_at_level ((k * (2 * F.local_pair_relation)) - n)).exi_111 + (F.E.model_at_level ((k * (2 * F.local_pair_relation)) - n)).matrix_action_weight (F.E.g v) (F.E.z v) F.local_pair_relation

private theorem valuation_bound_eq_mul : F.E.arithmetic_compatibility_of_three_comparisons = k * F.local_pair_relation := by
  simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.r_eq_of_denominator_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem node_bounded_integral_filtration (v : Fin k) : is_bounded_integral_filtration (F.E.z v) F.local_pair_relation := by
  have h := F.E.int v
  rwa [F.r_eq_of_denominator_ne_zero v] at h

private theorem unit_subobject_integral_eq_one : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := by
  rw [Fin_101.weight_integral_eq_double_sum]; exact A.mass

private theorem node_pair_ne_zero (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem integral_lift_nonneg (v : Fin k) (n : ℕ) : 0 ≤ F.exists_integral_lift_of_integer v n := by
  have h := Fin_101.subspace_measure_nonneg_1 (M := A.M)
    ((F.E.model_at_level ((k * (2 * F.local_pair_relation)) - n)).exists_glued_residue_data (F.E.g v) (2 * F.local_pair_relation) ⊓ exists_common_integral_basis (F.E.z v) F.local_pair_relation)
  simp only [exists_integral_lift_of_integer, SaturatedSiegelFamilyData.matrix_action_weight]
  linarith

theorem node_scalar_action_bound (v : Fin k) :
    ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n ≤ matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) := by
  have h_loc_4634 := valuation_bound_eq_mul F
  have h_le_1916 : 1 ≤ F.E.arithmetic_compatibility_of_three_comparisons := by rw [h_loc_4634]; have := F.two_le; have := F.one_le_pair_relation; nlinarith
  have hN : k * (2 * F.local_pair_relation) = 2 * F.E.arithmetic_compatibility_of_three_comparisons := by rw [h_loc_4634]; ring
  have hz := node_bounded_integral_filtration F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.local_pair_relation : ℝ) * (F.E.model_at_level e).exi_111 + (F.E.model_at_level e).matrix_action_weight (F.E.g v) (F.E.z v) F.local_pair_relation
    with hG
  have twisted_real_part_cosine_bound : ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n = ∑ e ∈ Finset.range (2 * F.E.arithmetic_compatibility_of_three_comparisons), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.exists_integral_lift_of_integer v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.local_pair_relation))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.exists_integral_lift_of_integer v j = G (k * (2 * F.local_pair_relation) - 1 - j + 1)
    rw [show k * (2 * F.local_pair_relation) - 1 - j + 1 = k * (2 * F.local_pair_relation) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.arithmetic_compatibility_of_three_comparisons), (F.E.model_at_level (e + 1)).exi_111 = F.E.arithmetic_compatibility_of_three_comparisons + ∑ w, (F.E.z w).mul_volume_ball_le_lintegral_of_circle_average := by
    simp only [weighted_atlas_transform.Data_1.polynomial_rank_eq]; exact Ari_102.PolynomialMatrixMethods.sum_local_contributions_eq F.E
  have hcon := bounded_filtration_sum_estimate F.E.toData_1 hg hz h_le_1916
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.node_value_eq v]; simp [gal_200, cast_int_matrix]
  have valuation_polynomial_data := (weighted_atlas_transform.matrix_action_weight_le hg F.E.exi_107 (F.E.z v) F.local_pair_relation hz).2
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at valuation_polynomial_data
  have h_loc_21451 := weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 F.E.toData_1 (node_pair_ne_zero F v)
  rw [twisted_real_part_cosine_bound]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold bounded_complexity_polynomial_locus
  rw [Mri_100.pairing_translate_left, Mri_100.pairing_translate_right, Mri_100.first_moment_translate, h_loc_21451, unit_subobject_integral_eq_one]
  linarith

theorem exceptional_set_pairing_bound (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤
             isi_100 (F.bounded_complexity_polynomial_locus v) * isi_100 ((F.E.exi_107.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ∧
      matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤ (2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ) := by
  have h_loc_4634 := valuation_bound_eq_mul F
  have hz := node_bounded_integral_filtration F v
  have hp0 := node_pair_ne_zero F v
  have hnn : ∀ x : A.M.F, 0 ≤ isi_100 x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), isi_100 (y.represents_ultralimit_scalar_action c) ^ 2 = isi_100 y ^ 2 + 2 * c * y.mul_volume_ball_le_lintegral_of_circle_average + c ^ 2 := by
    intro y c
    rw [← MetricCone.pairing_self_eq_norm_sq, ← MetricCone.pairing_self_eq_norm_sq, Mri_100.pairing_translate_left, Mri_100.pairing_translate_right, Mri_100.first_moment_translate,
      unit_subobject_integral_eq_one]
    ring
  have h_le_5883 : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set pair_eq_code_of_equality := F.E.exi_107.exi_113 ((F.node v : ℚ), 1) with eq_zero_of_rat_mul_integral
  have form_nonneg_of_mem : isi_100 pair_eq_code_of_equality ^ 2 = isi_100 (F.E.exi_107.exi_113 p) ^ 2 := by
    rw [← F.E.exi_107.invariant_eq_square hp0, ← F.E.exi_107.invariant_eq_square hp]
  have hm0 : pair_eq_code_of_equality.mul_volume_ball_le_lintegral_of_circle_average = (F.E.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 F.E.toData_1 hp0, weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 F.E.toData_1 hp]
  have h_loc_6445 : isi_100 (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) = isi_100 ((F.E.exi_107.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) := by
    rw [← Real.sqrt_sq (hnn (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons)), ← Real.sqrt_sq (hnn ((F.E.exi_107.exi_113 p).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons)),
      hsq, hsq, form_nonneg_of_mem, hm0]
  have hip : matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤ isi_100 (F.bounded_complexity_polynomial_locus v) * isi_100 (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) :=
    (le_abs_self _).trans (MetricCone.abs_bilinear_form_le_1 _ _)
  refine ⟨by rw [← h_loc_6445]; exact hip, ?_⟩
  have hlo_118 : (0 : ℝ) ≤ F.local_pair_relation := Nat.cast_nonneg _
  have h_loc_21076 : (0 : ℝ) ≤ F.E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have coordinate_height_bound_one := IntegralMatrices.exists_uniform_weight_power_bound hz
  have hz2 := abs_le.1 (IntegralMatrices.abs_projection_le_of_bounded hz)
  have hf := weighted_atlas_transform.Data_1.integral_filtration_at_infty F.E.toData_1 hp0
  rw [← eq_zero_of_rat_mul_integral] at hf
  have hf1 := IntegralMatrices.exists_uniform_weight_power_bound hf
  have hf2 := abs_le.1 (IntegralMatrices.abs_projection_le_of_bounded hf)
  have hzs : isi_100 (F.bounded_complexity_polynomial_locus v) ≤ 2 * F.local_pair_relation := by
    refine h_le_5883 _ _ (hnn _) (by positivity) ?_
    rw [show F.bounded_complexity_polynomial_locus v = (F.E.z v).represents_ultralimit_scalar_action F.local_pair_relation from rfl, hsq]
    nlinarith [mul_le_mul coordinate_height_bound_one coordinate_height_bound_one (hnn _) hlo_118, mul_le_mul_of_nonneg_left hz2.2 hlo_118]
  have pairing_sub_left : isi_100 (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤ 2 * F.E.arithmetic_compatibility_of_three_comparisons := by
    refine h_le_5883 _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) h_loc_21076, mul_le_mul_of_nonneg_left hf2.2 h_loc_21076]
  calc matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤ isi_100 (F.bounded_complexity_polynomial_locus v) * isi_100 (pair_eq_code_of_equality.represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) := hip
    _ ≤ (2 * F.local_pair_relation) * (2 * F.E.arithmetic_compatibility_of_three_comparisons) := mul_le_mul hzs pairing_sub_left (hnn _) (by positivity)
    _ = ((2 * F.local_pair_relation : ℕ) : ℝ) * ((k * (2 * F.local_pair_relation) : ℕ) : ℝ) := by rw [h_loc_4634]; push_cast; ring

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions

module
public import P.CoordinatesOfWeightOperator_M75473
public import P.ExistsChartForParameterFiber_M97304
public import P.HeightSmul_M73955
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureUnions

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem pow_mul_log_le_fraction {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have h_loc_20382 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos h_loc_20382 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos h_loc_20382 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos h_loc_20382 8)]; linarith
  have h_ne_zero_275 : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have h_le_6265 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos h_loc_20382 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt h_loc_20382.le
  have h_le_4414 := Real.sqrt_pos.2 h_loc_20382
  have level_ne_one : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos h_le_4414
    rw [Real.log_sqrt h_loc_20382.le] at this
    linarith
  have h_le_4165 : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left h_le_4165 (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt h_loc_20382.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left level_ne_one hP0.le
  have map_ring_bifiltration_exp_mul_exp : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have lie_bracket_matrix_intertwine : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 h_loc_20382).le
    linarith
  have bracket_eq_zero_of_fixed : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [h_le_6265]
  nth_rewrite 2 [h_ne_zero_275]
  linarith

theorem operator_coordinate_weight_le_one (β : ℝ) (r : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) : (operator_coordinate_weight β r l : ℝ) ≤ 1 := by
  have h : ((coordinates_of_weight_operator β r - l + r : ℕ) : ℝ≥0) ≤ (scale_threshold β r : ℝ≥0) := by
    exact_mod_cast (show coordinates_of_weight_operator β r - (l : ℕ) + r ≤ scale_threshold β r by unfold scale_threshold; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold operator_coordinate_weight
  exact_mod_cast this

theorem coordinate_weight_le_add_one (β : ℝ) (r : ℕ) : ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => operator_coordinate_weight_le_one β r l).trans ?_
  simp

theorem height_change_box_modulus {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : marked_geometric_fiber) (q' : ℕ) [NeZero q'] (Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)) :
    specialized_height_data (change_box_modulus (β := β) v q' Y) ≤ specialized_height_data Y := by
  have h1 := ExtendedRiemannHypothesis_1.complex_period_condition.height_coordinate_factor_le (w := w) (q := fun _ : AdmissibleScale Φ β r => q) (q' := fun _ : AdmissibleScale Φ β r => q')
    v (2 * r : ℝ≥0) (Inv_100.smul (scale_threshold β r : ℝ≥0) Y)
  rw [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FinitePrimeWeights.height_smul] at h1
  unfold change_box_modulus
  rw [ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FinitePrimeWeights.height_smul]
  have hρ : (0 : ℝ) < (scale_threshold β r : ℝ) := by
    have : 0 < scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem separated_scale_estimate_1 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (h_ne_zero_699 : 0 ≤ W) (polynomial_condition_6 : W ≤ r' + 1) (hr : SeparatedScaleBounds S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have h_loc_6710 := hr.power_lower_bound
  have h_le_5167 := hr.inv_scale_le
  have hδ1 := hr.inv_le_one_1
  have valuation_extension_6 := hr.log_identity
  have h_loc_2220 := hr.bound_refl
  have h_loc_20382 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr h_loc_20382) h_le_5167
  have h_loc_12726 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_loc_20382]; linarith [Real.exp_one_lt_d9]
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_loc_25007 : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with h_arg_14139
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_ne_zero_861 : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with h_loc_21112
  have h_le_5470 : A ≤ A * Real.log S₁ := le_mul_of_one_le_right h_ne_zero_861 h_loc_12726
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with h_arg_4920
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_le_3586 : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have h_loc_22652 : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with h_arg_14565
  have h_loc_4662 : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [h_loc_4662]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have h_loc_22762 : σ ≤ (r' + 1) * A := by rw [h_loc_4662]; exact mul_le_mul_of_nonneg_right h_loc_22652 h_ne_zero_861
  have h_loc_3705 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_loc_654 : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_ne_zero_839 : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have h_le_1183 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := pow_mul_log_le_fraction h_le_1183 valuation_extension_6
  have h_loc_173 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_le_6265
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_loc_173
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_loc_173
  have lift_compatibility_of_intertwining : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_loc_173
  have h_loc_1476 : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right polynomial_condition_6 hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have spe_100 : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have finite_prime_condition_of_max_valuation_diff : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg h_ne_zero_699 (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have spe_100 : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have h_lt_821 : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ prime_bound_le]; rw [div_le_iff₀ h_loc_20382] at h_le_5167; linarith
  have h_le_4957 : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_loc_10511 : σ ≤ S₁ := by linarith
  have h_loc_6959 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul h_loc_10511 h_lt_821 (one_div_pos.mpr prime_bound_le).le h_loc_20382.le
  have h_le_5807 : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) prime_bound_le) h_loc_6959
    rw [Real.log_pow] at this; push_cast at this; linarith
  have shifted_commutator_sandwich_eq_zero : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have mul_106 : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right h_loc_22762 (by linarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_loc_16296 : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have scaled_product_le_scaled_sq : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left h_loc_16296 (by linarith)
  have connected_invariant_open_comparison : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have card_orthogonal_set_le : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have differential_generating_system_seven : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, h_loc_10511, by linarith, by linarith, by linarith, by linarith, h_loc_16296⟩

theorem scaled_radius_bound {t K r' X B R δ o R₀ h_loc_12472 : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (h_le_3251 : R + δ ≤ X) (h_loc_16296 : h_loc_12472 ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * h_loc_12472 + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left h_le_3251 (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have map_ring_bifiltration_exp_mul_exp : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have lie_bracket_matrix_intertwine : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have bracket_eq_zero_of_fixed : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * h_loc_12472 + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have bracket_map_of_fixed_vector := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem chain_matrix_error_bound {t K ChainMatrixConditions B r' ν o δ R₀ filtration_degree_additivity RationalMatrixFamilyBounds h_arg_1650 integer_index_set h_loc_2498 M exponential_coordinate_list mv_polynomial_continuity_condition ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ℝ} (prime_measure_eq_4 : ad_mul_vec_eq_inclusion_mul_ad_mul_projection = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|ChainMatrixConditions| + 1) ≤ K) (hB : 1 ≤ B) (submodule_independence : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (h_loc_21703 : 0 ≤ RationalMatrixFamilyBounds) (h_le_4220 : 0 ≤ exponential_coordinate_list) (exponential_coordinates : exponential_coordinate_list ≤ 7 / 5)
    (h_le_5419 : 0 ≤ mv_polynomial_continuity_condition) (matrix_polynomial_data_1 : mv_polynomial_continuity_condition ≤ 2 * Real.log (2 * R₀)) (h_le_3563 : 0 ≤ h_loc_2498) (first_period_eq : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (h_loc_15685 : h_loc_2498 ≤ 3 * M ^ 2)
    (h_loc_22387 : integer_index_set ≤ 3 * (t * (filtration_degree_additivity + (r' + 1) * RationalMatrixFamilyBounds + 3 * RationalMatrixFamilyBounds)))
    (hF : h_arg_1650 ≤ integer_index_set + ChainMatrixConditions * ad_mul_vec_eq_inclusion_mul_ad_mul_projection ^ 2 * exponential_coordinate_list * h_loc_2498 + ChainMatrixConditions * ad_mul_vec_eq_inclusion_mul_ad_mul_projection * R₀ * mv_polynomial_continuity_condition) :
    h_arg_1650 / (ad_mul_vec_eq_inclusion_mul_ad_mul_projection * t) ≤ filtration_degree_additivity + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * RationalMatrixFamilyBounds := by
  subst prime_measure_eq_4
  have exc_101 : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg ChainMatrixConditions]
  have h_le_3926 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have h_mem_1528 : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_loc_24179 : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self first_period_eq h_loc_24179
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← submodule_independence]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have adj_101 : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) h_mem_1528
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have polynomial_extension : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * RationalMatrixFamilyBounds * ((r' + 1) + 3) ≤ t * RationalMatrixFamilyBounds * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) h_loc_21703)
  have f2 : ChainMatrixConditions * (9 * exponential_coordinate_list * h_loc_2498) ≤ |ChainMatrixConditions| * (9 * exponential_coordinate_list * h_loc_2498) :=
    mul_le_mul_of_nonneg_right (le_abs_self ChainMatrixConditions) (mul_nonneg (mul_nonneg (by norm_num) h_le_4220) h_le_3563)
  have map_ring_bifiltration_exp_mul_exp : exponential_coordinate_list * h_loc_2498 ≤ 7 / 5 * h_loc_2498 := mul_le_mul_of_nonneg_right exponential_coordinates h_le_3563
  have lie_bracket_matrix_intertwine : |ChainMatrixConditions| * (9 * exponential_coordinate_list * h_loc_2498) ≤ |ChainMatrixConditions| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have bracket_eq_zero_of_fixed : 4574 * |ChainMatrixConditions| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ChainMatrixConditions]) adj_101
  have bracket_map_of_fixed_vector : ChainMatrixConditions * (3 * R₀ * mv_polynomial_continuity_condition) ≤ |ChainMatrixConditions| * (3 * R₀ * mv_polynomial_continuity_condition) :=
    mul_le_mul_of_nonneg_right (le_abs_self ChainMatrixConditions) (mul_nonneg (by linarith) h_le_5419)
  have trace_matrix_mul_vec_eq_zero : |ChainMatrixConditions| * (3 * R₀ * mv_polynomial_continuity_condition) ≤ |ChainMatrixConditions| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left matrix_polynomial_data_1 (by linarith)) (abs_nonneg _)
  have measure_bound_at_eight : 6 * |ChainMatrixConditions| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ChainMatrixConditions]) (mul_nonneg (by linarith) h_le_3926)
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasureUnions


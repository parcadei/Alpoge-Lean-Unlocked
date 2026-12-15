module

public import P.SquareCornerBoundsMap_M16091
import P.IndependentFactorEstimate_M13521
import P.IndepCoordRestrict_M21759
import P.ResidueCellEstimateComparison_M73642
import P.HeightLeOfSumBounds_M10499
import P.LocalSizeAddLe_M30703
import P.InvariantSiegelFamilyExt_M89178
import P.SumCharacterEqJointCondition_M70864
import P.DistMidSqLe_M89966

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMetricWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem orthogonal_add_left_comm {f g Θ : w.A.M.F} (h : matrix_family_bilinear_form f (g ⊞₂ Θ) ≤ matrix_family_bilinear_form f g + matrix_family_bilinear_form f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := ModularMeasure_8.bilinear_additivity_defect f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem midpoint_dist_le_half {X : Type} [MetricSpace X] [Had_100 X] (a b : X) :
    dist (Had_100.mid a b) a ≤ dist a b / 2 ∧ dist (Had_100.mid a b) b ≤ dist a b / 2 := by
  have h1 := Had_100.dist_midpoint_sq_le a b a
  have h2 := Had_100.dist_midpoint_sq_le a b b
  rw [dist_self, dist_comm a (Had_100.mid a b)] at h1
  rw [dist_self, dist_comm b (Had_100.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := Had_100.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := Had_100.mid a b) (y := b)]

theorem midpoint_dist_comparison {X : Type} [MetricSpace X] [Had_100 X] {a b b' m minpoly_estimate : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (Had_100.mid a b) a)
    (hb : dist m minpoly_estimate ≤ dist (Had_100.mid a b) b) (h_loc_1919 : dist minpoly_estimate b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (Had_100.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, dot_product_singleton_words⟩ := midpoint_dist_le_half a b
  have parabolic_automorphism_of_scale : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m minpoly_estimate b').trans (by linarith [hb.trans dot_product_singleton_words])
  have hc := Had_100.dist_midpoint_sq_le a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have uniform_bound_self_adjoint_integral_matrix : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have exists_subst_hom_preserving_constant : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem product_error_estimate (hT : modular_divisibility_data_condition_1 sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (has_matrix_derivative_at_ratio : 0 ≤ d) :
    √((2 * (√s * neg_mul_error_bound sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * neg_mul_error_bound sc 2) + 2 * √(6 * s / sc.T))) ≤
      neg_mul_error_bound sc 3 * √s := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_loc_16402 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with h_arg_14208
  have e2 : neg_mul_error_bound sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have spe_100 : neg_mul_error_bound sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, spe_100]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with double_block_equiv_1
  set indexed_polynomial_row := T ^ (-((1 / 3 : ℝ) ^ 3)) with specialize_rename_eq_aeval
  set t := T ^ (1 / 1000 : ℝ) with ht
  have h_lt_38 : 0 < E2 := Real.rpow_pos_of_pos adj_101 _
  have h_le_7434 : 0 < indexed_polynomial_row := Real.rpow_pos_of_pos adj_101 _
  have h_le_1398 : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := Real.one_le_rpow pol_110 (by norm_num)
  have h_loc_17881 : √T * √T = T := Real.mul_self_sqrt adj_101.le
  have h_le_2031 : 0 < √T := Real.sqrt_pos.2 adj_101
  have h_loc_21707 : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := h_loc_16402
  have h_le_3084 : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h_loc_21707
  have h_loc_2946 : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg adj_101.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have h_le_4168 : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [h_loc_2946, div_le_div_iff₀ adj_101 h_le_2031]
    nlinarith
  have h_loc_6424 : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [double_block_equiv_1, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_le_4312 : 6 / T ≤ E2 ^ 2 := by
    rw [h_loc_6424]
    exact h_le_4168.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_lt_1280 : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt h_le_4312
      _ = E2 := Real.sqrt_sq h_lt_38.le
  have h_loc_1410 : 0 ≤ √t := Real.sqrt_nonneg t
  have h_loc_12910 : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt mem_base_of_mem_dvr_localizations
  have h_lt_382 : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_loc_23151 : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_2053 : indexed_polynomial_row ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [specialize_rename_eq_aeval, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_7837 : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := h_loc_16402
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hlo_102 : 48 * (E2 * √t) ≤ indexed_polynomial_row ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have height_bound_prod : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = indexed_polynomial_row ^ 2 := by
      rw [h_loc_23151, h_loc_2053, double_block_equiv_1, ← Real.rpow_add adj_101, ← Real.rpow_add adj_101]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (h_loc_7837.trans hc) hpos
      _ = indexed_polynomial_row ^ 2 := by rw [mul_comm]; exact height_bound_prod
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have h_loc_5812 : r ^ 2 = s := Real.sq_sqrt hs0
  have h_loc_11502 : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have h_loc_1516 : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [h_loc_11502]
  rw [h_loc_1516] at hd
  have h_le_3642 : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have h_ne_zero_861 : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have h_loc_9582 : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have h_loc_3535 : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (h_le_1398.trans h_loc_12910) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have height_bound_prod : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (indexed_polynomial_row * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * indexed_polynomial_row ^ 2 := mul_le_mul_of_nonneg_left hlo_102 (by positivity)
      _ = (indexed_polynomial_row * r) ^ 2 := by ring
  calc _ ≤ √((indexed_polynomial_row * r) ^ 2) := Real.sqrt_le_sqrt height_bound_prod
    _ = indexed_polynomial_row * r := Real.sqrt_sq (by positivity)

end ExtendedRiemannHypothesis_1.FiniteMetricWeights

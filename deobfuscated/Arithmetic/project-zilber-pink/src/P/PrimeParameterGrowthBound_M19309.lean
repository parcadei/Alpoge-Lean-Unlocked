module
public import P.GaloisCongruenceAndLocalMeasureEstimat_M17333
public import P.ScaleFactor_M09715
public import P.ThresholdNonneg_M81228
public import P.WeightedLowerBoundLeOne_M89322

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.NonnegativeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem real_weight_kernel_le_one {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : real_weight_kernel t lam μ ≤ 1 := by
  unfold real_weight_kernel real_weight_2 positive_part_div_scale
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem measurable_real_weight_kernel (t lam : ℝ) : Measurable (real_weight_kernel t lam) := by
  unfold real_weight_kernel real_weight_2 positive_part_div_scale
  fun_prop

theorem auxiliary_parameters_nonnegative {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : nonnegative_function_family_bound m (exists_uniform_auxiliary_parameters γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (RealMeasure_1.measurable_auxiliary_parameter h_le_3720 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (RealMeasure_1.auxiliary_parameters_antitone (by positivity) r (Nat.le_succ i))
  · funext μ
    show (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) _ r i).toNNReal = 0
    rw [RealMeasure_1.auxiliary_parameter_eq_zero (hγ μ) hB r (hm.trans hi)]
    simp

theorem auxiliary_parameter_le_quarter {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (exists_uniform_auxiliary_parameters γ e r i μ : ℝ) ≤ r / 4 := by
  show ((RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)]
  exact RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he r i

theorem auxiliary_parameter_le_succ_add (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (exists_uniform_auxiliary_parameters γ e r i μ : ℝ) ≤ exists_uniform_auxiliary_parameters γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e r i).toNNReal : ℝ) ≤ ((RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _), Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)]
  exact RealMeasure_1.auxiliary_parameter_le_succ_add_1 he r i

theorem kernel_parameters_log_lipschitz {t lam : ℝ} (ht : 0 < t) (core_of_structural_hypotheses : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(exists_uniform_auxiliary_parameters (real_weight_kernel t lam) e r i μ : ℝ) - exists_uniform_auxiliary_parameters (real_weight_kernel t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (exists_uniform_auxiliary_parameters (real_weight_kernel t lam) e r i x : ℝ) = RealMeasure_1.exists_uniform_auxiliary_parameters (real_weight_kernel t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)
  rw [hc, hc]
  have h1 := RealMeasure_1.auxiliary_parameter_lipschitz (γ := real_weight_kernel t lam μ) (γ' := real_weight_kernel t lam μ') he r i
  have hg : ∀ x, 0 < x → real_weight_kernel t lam x = prime_power_residue_family_condition.local_exponent_sum_sub_correction t lam x := by
    intro x hx
    unfold real_weight_kernel real_weight_2 positive_part_div_scale prime_power_residue_family_condition.local_exponent_sum_sub_correction
    rw [max_eq_left hx.le]
    ring
  have h2 := prime_power_residue_family_condition.positive_part_log_lipschitz ht core_of_structural_hypotheses hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (real_weight_kernel t lam μ) 0 - max (real_weight_kernel t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem kernel_parameter_rescaling {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    exists_uniform_auxiliary_parameters (scale_factor k lam) e N = exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (RealMeasure_1.exists_uniform_auxiliary_parameters (scale_factor k lam μ) e N i).toNNReal =
    (RealMeasure_1.exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : scale_factor k lam μ = real_weight_kernel (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold scale_factor real_weight_kernel real_weight_2 positive_part_div_scale
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : scale_factor k lam μ ≤ 0 := by
      unfold scale_factor
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have intertwine_transformed_operator : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [intertwine_transformed_operator]
      linarith
    have h2 : real_weight_kernel (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold real_weight_kernel real_weight_2 positive_part_div_scale
      rw [max_eq_right hμ.le]
      simp
    rw [RealMeasure_1.auxiliary_parameters_eq_zero_1 h1 he, RealMeasure_1.auxiliary_parameters_eq_zero_1 h2 he]

theorem auxiliary_parameter_zero (γ : ℝ → ℝ) (e : ℝ) : exists_uniform_auxiliary_parameters γ e 0 = 0 := by
  funext i μ
  show (RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e 0 i).toNNReal = 0
  simp [RealMeasure_1.exists_uniform_auxiliary_parameters]

theorem integer_object_local (H N' : ℕ) : Loc (integer_observable H N') := by
  refine ⟨{sum_sq_norm_inner_matrix_mul_vec_eq H 0, sum_sq_norm_inner_matrix_mul_vec_eq N' 1}, fun x y hxy => ?_⟩
  have h0 : x (sum_sq_norm_inner_matrix_mul_vec_eq H 0) = y (sum_sq_norm_inner_matrix_mul_vec_eq H 0) := hxy _ (by simp)
  have h1 : x (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) = y (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) := hxy _ (by simp)
  simp only [integer_observable, exists_uniform_adjoint_residual_bound, exists_geometric_bound_of_generators]
  rw [h0, h1]

theorem integer_core_local (N' : ℕ) : Loc (integer_coordinate_1 N') := by
  refine ⟨{sum_sq_norm_inner_matrix_mul_vec_eq N' 2, sum_sq_norm_inner_matrix_mul_vec_eq N' 1}, fun x y hxy => ?_⟩
  have h0 : x (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) = y (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) := hxy _ (by simp)
  have h1 : x (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) = y (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) := hxy _ (by simp)
  simp only [integer_coordinate_1, exists_uniform_adjoint_residual_bound, exists_geometric_bound_of_generators]
  rw [h0, h1]

theorem prime_parameter_growth_bound {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (h_loc_3728 : Real.log S ≤ L) (h_loc_10339 : Real.log G ≤ L) (h_loc_10063 : Real.log Y ≤ L) (hY : 1 ≤ Y) (coordinate_height_bound_one : 1 ≤ z)
    (h_mem_158 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (homogeneous_pred : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have h_le_4437 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_le_6533 : 0 < σ := by linarith
  have h_loc_10208 : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have h_loc_8439 : 0 < z := by linarith
  have h_loc_5242 : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log h_loc_8439 h_mem_158
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_le_5807 : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) h_loc_10208
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) h_loc_8439.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_le_1756 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_le_7740 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_le_6533.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with h_arg_14139
  have h_ne_zero_861 : 0 ≤ A := by rw [h_arg_14139, hA]; linarith
  have matrix_submodule_law : A ≤ 5 * L := by rw [h_arg_14139, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_lt_505 : 0 ≤ ρ := by positivity
  have h_loc_13210 : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_le_6533.le
    linarith
  have h_le_1071 : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left matrix_submodule_law h_le_6533.le
    rw [hρ]; linarith
  have h_le_2977 : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ h_lt_505 h_le_1071 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have h_lt_904 : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have h_le_636 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have h_le_6593 : 0 ≤ lam := le_trans (by positivity) homogeneous_pred
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left h_le_2977 h_le_6593
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 h_lt_904 h_le_636 (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have lie_103 : 0 ≤ N := by linarith
  have h_loc_23704 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) homogeneous_pred
  have period_coordinates_2 : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have h_mem_2075 : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul coordinate_height_bound_one period_coordinates_2 (by norm_num) h_loc_8439.le
    linarith
  have h_loc_9582 : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_mem_2075 h_le_6593
    linarith
  have h_loc_17465 := mul_le_mul_of_nonneg_left hT lie_103
  have h_le_7064 := mul_le_mul_of_nonneg_left h_loc_23704 lie_103
  have h_loc_9978 := mul_le_mul_of_nonneg_left h_loc_9582 lie_103
  have root_relations : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have h_le_389 : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have h_loc_21996 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [h_le_389] at h_loc_17465
  rw [h_loc_21996] at h_loc_9978
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem log_scale_product_le {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (h_loc_24771 : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (h_loc_18029 : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have h_le_6454 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_loc_18354 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := h_loc_6700.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have h_loc_5194 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_le_6189 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg h_le_6454
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) h_le_6189
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left h_loc_5194 (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end com_125.NonnegativeMeasures

module

public import P.DistSqLeTwiceDerivationDefect_M51409

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace RealInterpolation

theorem le_sqrt_of_quadratic_bound {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have h_lt_505 : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have exc_101 : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have mem_base_of_mem_dvr_localizations : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have h_loc_16547 : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos exc_101 h_lt_505
    have hr1 : t / ρ ≤ 1 := (div_le_one h_lt_505).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have mul_106 : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, h_loc_16547]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left mul_106 exc_101
    rw [div_le_iff₀ h_lt_505] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have h_le_2977 : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc h_le_2977)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have h_le_7389 : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ h_le_2977] at hrx
    nlinarith [mul_le_mul_of_nonneg_left h_le_7389 hr0.le, mul_pos hr0 hc]

end RealInterpolation

namespace MetricApproximationData

variable (S : MetricApproximationData 𝔏 X)

theorem cone_square_expansion_with_defect {n : X} (hn : n ∈ S.AnalyticParametrization) {u z : Mri_100 𝔏} (hu : admissible_field_set u) (hz : admissible_field_set z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.local_exponent_sum_sub_correction n z (S.R n u) ≤
      (r : ℝ) ^ 2 * isi_100 z ^ 2 / 2 + r * matrix_family_bilinear_form u z + S.local_derivation_defect n u z := by
  have h_loc_6305 : n ∈ S.Z := S.parametrization_subset hn
  have h_loc_17113 : S.R n u ∈ S.Z := S.maps_into_target n hn u hu
  have h_ne_zero_640 : admissible_field_set (r • z) := admissible_field_set_smul hz r
  have h_loc_22801 : S.R n (r • z) ∈ S.Z := S.maps_into_target n hn _ h_ne_zero_640
  have h0 : admissible_field_set (0 : Mri_100 𝔏) := Mri_100.projection_eq_zero_of_galois
  have hcmp := S.cmp n hn (S.R n u) h_loc_17113 (r • z) h_ne_zero_640
  rw [S.dist_transform_eq n hn u hu, gauss_valuation_smul, S.bound_smul _ h_loc_17113 r z hz, S.bound_smul _ h_loc_6305 r z hz] at hcmp
  have hlip := S.abs_sub_le_mul_dist (S.R n u) h_loc_17113 (S.R n (r • z)) h_loc_22801 u 0 hu h0
  rw [S.eq_zero_of_derivation_relation _ h_loc_17113, S.eq_zero_of_derivation_relation _ h_loc_22801, sub_zero, sub_zero] at hlip
  have h_loc_19254 : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ isi_100 u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.add_bilinear_le_transform n hn u u hu hu
  rw [pairing_self_eq_norm_sq] at hR
  have hmono := S.local_derivation_defect_smul_mono hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have h_loc_20176 : S.local_derivation_defect n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * matrix_family_bilinear_form u z := by
    unfold local_derivation_defect local_exponent_sum_sub_correction
    rw [matrix_family_bilinear_form_smul_right]
  rw [h_loc_20176] at hmono
  have has_matrix_derivative_at_ratio := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := matrix_norm_nonneg u
  unfold local_exponent_sum_sub_correction
  nlinarith [sq_nonneg (isi_100 u - dist (S.R n u) (S.R n (r • z)))]

theorem scaled_parameter_lower_bound {n : X} (hn : n ∈ S.AnalyticParametrization) {u z : Mri_100 𝔏} (hu : admissible_field_set u) (hz : admissible_field_set z)
    {κ e ρ : ℝ} (hκ : |matrix_family_bilinear_form u z| ≤ κ) (he : S.local_exponent_sum_sub_correction n u (S.R n z) ≤ e) (hzρ : isi_100 z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.local_exponent_sum_sub_correction n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.local_derivation_defect n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have h_le_6257 : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.cone_square_expansion_with_defect hn hu hz h_le_6257
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : isi_100 z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg z) hzρ 2
  have rea_104 : r ^ 2 * isi_100 z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.local_derivation_defect n u z = S.local_exponent_sum_sub_correction n u (S.R n z) - matrix_family_bilinear_form u z := rfl
  have h_le_1469 := neg_abs_le (matrix_family_bilinear_form u z)
  have h_loc_8506 : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.local_derivation_defect n z u = S.local_exponent_sum_sub_correction n z (S.R n u) - matrix_family_bilinear_form u z := by
    unfold local_derivation_defect
    rw [matrix_family_pairing_comm]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + matrix_family_bilinear_form u z by linarith),
      mul_nonneg hr0.le h_loc_8506]
  · rw [hD]
    nlinarith

theorem local_defect_bounds {n : X} (hn : n ∈ S.AnalyticParametrization) {u z : Mri_100 𝔏} (hu : admissible_field_set u) (hz : admissible_field_set z)
    {κ e : ℝ} (hκ : |matrix_family_bilinear_form u z| ≤ κ) (he : S.local_exponent_sum_sub_correction n u (S.R n z) ≤ e) :
    0 ≤ S.local_derivation_defect n u z ∧ S.local_derivation_defect n u z ≤ e + κ := by
  have h0 := S.local_derivation_defect_nonneg hn hu hz
  have h1 : S.local_derivation_defect n u z = S.local_exponent_sum_sub_correction n u (S.R n z) - matrix_family_bilinear_form u z := rfl
  have := neg_abs_le (matrix_family_bilinear_form u z)
  exact ⟨h0, by linarith⟩

theorem bounded_local_defect_estimate {n : X} (hn : n ∈ S.AnalyticParametrization) {u z : Mri_100 𝔏} (hu : admissible_field_set u) (hz : admissible_field_set z)
    {κ e ρ : ℝ} (hκ : |matrix_family_bilinear_form u z| ≤ κ) (he : S.local_exponent_sum_sub_correction n u (S.R n z) ≤ e) (h_le_7055 : e + κ ≤ 1)
    (hzρ : isi_100 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.local_derivation_defect n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.local_defect_bounds hn hu hz hκ he
  exact RealInterpolation.le_sqrt_of_quadratic_bound hρ (h0.trans h1) h_le_7055 fun r hr0 hr1 =>
    (S.scaled_parameter_lower_bound hn hu hz hκ he hzρ hr0 hr1).2

theorem bounded_radius_estimate {n : X} (hn : n ∈ S.AnalyticParametrization) {u z : Mri_100 𝔏} (hu : admissible_field_set u) (hz : admissible_field_set z)
    {κ e ρ : ℝ} (hκ : |matrix_family_bilinear_form u z| ≤ κ) (he : S.local_exponent_sum_sub_correction n u (S.R n z) ≤ e) (h_le_7055 : e + κ ≤ 1)
    (hzρ : isi_100 z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.local_exponent_sum_sub_correction n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.local_defect_bounds hn hu hz hκ he
  have h := RealInterpolation.le_sqrt_of_quadratic_bound hρ (h0.trans h1) h_le_7055 fun r hr0 hr1 =>
    (S.scaled_parameter_lower_bound hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem small_defect_step_bound {n : X} (hn : n ∈ S.AnalyticParametrization) {u z : Mri_100 𝔏} (hu : admissible_field_set u) (hz : admissible_field_set z)
    (valuation_polynomial_data : filtration_condition_1 u) (hzb : filtration_condition_1 z)
    {κ e ρ : ℝ} (hκ : |matrix_family_bilinear_form u z| ≤ κ) (he : S.local_exponent_sum_sub_correction n u (S.R n z) ≤ e) (h_le_7055 : e + κ ≤ 1)
    (hzρ : isi_100 z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨prime_bound_le, hδ⟩ := S.local_defect_bounds hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := prime_bound_le.trans hδ
  have hA := S.dist_sq_le_twice_derivation_defect hn hu hz hzb
  have hB := S.dist_sq_le_twice_derivation_defect hn hz hu valuation_polynomial_data
  rw [binary_sum_comm z u] at hB
  have hD := S.bounded_local_defect_estimate hn hu hz hκ he h_le_7055 hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have tan_101 : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have rat_norm_inv_two_le_one : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have h_lt_505 : 0 ≤ ρ := by linarith
  have h_lt_60 : √ρ ^ 2 = ρ := Real.sq_sqrt h_lt_505
  have h_le_8065 : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have h_le_7972 : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr h_le_7055
  have h_le_4414 : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have adj_101 : 0 ≤ 2 * √ρ * q := by positivity
  have polynomial_relation_iff : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, h_lt_60, rat_norm_inv_two_le_one]
  have h_le_6177 : 0 ≤ ρ * √(e + κ) := mul_nonneg h_lt_505 h_le_4414
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg adj_101 two_ne_zero).mp ?_
    rw [polynomial_relation_iff]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg adj_101 two_ne_zero).mp ?_
    rw [polynomial_relation_iff]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg h_le_8065 tan_101]

end MetricApproximationData

end ExtendedRiemannHypothesis_1.Sub_100


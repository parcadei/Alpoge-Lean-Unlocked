module
public import P.ExistsWeightApproximation_M67128
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.FiltrationLevelLowerEstimate_M41516
public import P.SmulStepBounds_M76334
public import P.EventuallyAvoidSmallDivisors_M72055
public import P.DistNormalizeLeOfZero_M88122
public import P.DistNormalizedEqAbsShift_M03228

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

set_option maxHeartbeats 800000 in
open Classical in
theorem factorial_unit_matrix_bound (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {Hn : ℕ} (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) (exh_100 : Real.log Hn ≤ S) (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 1 ≠ 0)
    {u : A.M.F} (transform_polynomial_pair : A.type_a_weight_parity_condition u) {h_loc_7156 : ℝ} (hu : filtration_level_condition u h_loc_7156) {t ρ₀ : ℝ} (ht : 1 ≤ t) (h_le_1312 : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (h_le_5966 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.hol_101 δ fun P => ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
        (∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
        (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 = 0 → ∀ z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F,
          dist (A.map_105 P w) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.map_105 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have hlo_118 : 0 ≤ R := PrimeMatrices.filtration_level_nonneg (paired_integrals_unit A) (hy ⟨0, hk⟩).range
  have h_le_7211 : 0 ≤ h_loc_7156 := PrimeMatrices.filtration_level_nonneg (paired_integrals_unit A) hu
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with h_arg_9986
  have h_le_4124 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [h_arg_9986]
    push_cast
    linarith
  have h_loc_13186 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one hlo_118
    rw [h_arg_9986]
    push_cast
    linarith
  choose z h_arg_11973 h_arg_14693 h_loc_5154 h_arg_13993 h_arg_4513 h_arg_5896 using
    fun v => exists_filtration_approximation hA (hy v) one_pos h_le_4124
  simp only [mul_one] at h_arg_13993 h_arg_4513 h_arg_5896
  unfold filtration_comparison at h_arg_5896
  have hzint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R' := fun v => PrimeMatrices.bounded_integral_filtration_2 (h_arg_14693 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => PrimeMatrices.reduced_projective_point (exists_factorial_unit_threshold_of_std v) with h_arg_6070
  have hnd : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := fun v => PrimeMatrices.polynomial_of_reduced_coordinates (exists_factorial_unit_threshold_of_std v)
  have h_inj_127 : Function.Injective nd := PrimeMatrices.reduced_projective_injective hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with h_arg_7554
  have int_109 : ∀ v, Z (nd v) = z v := fun v => by simp only [h_arg_7554, Function.leftInverse_invFun h_inj_127 v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with h_arg_13415
  have h_loc_22657 : weighted_atlas_transform.field_range_le_of_ratios_generate s₀ = (0, 1) := rfl
  have h_ne_zero_986 : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * (0, 1).1 + exists_factorial_unit_threshold_of_std v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨h_ne_138, h_loc_8791, h_loc_4914, eventually_common_zero_condition, h_arg_2681, h_arg_7783, h_arg_11246⟩ :=
    uniform_box_estimate (p := (0, 1)) hA exists_factorial_unit_threshold_of_std dif_105 hap hH (by simp [isCoprime_zero_left]) h_ne_zero_986 nd hnd Z
      (fun v => by rw [int_109]; exact h_arg_11973 v) (fun v => by rw [int_109]; exact hzint v) s₀ (by simp [h_loc_22657])
  set F := projective_interpolant nd Z R' s₀ with h_loc_13165
  let E : A.IntegralUnimodularTuple k :=
    { g := fun v => cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v)
      det := fun v => by
        have h := dif_105 v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((exists_factorial_unit_threshold_of_std v 0 0 : ℚ) * exists_factorial_unit_threshold_of_std v 1 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      exists_uniform_weight_relation := fun v w hvw => by
        change ((exists_factorial_unit_threshold_of_std v 0 0 : ℚ) * exists_factorial_unit_threshold_of_std w 0 1) ≠ exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      exists_factorial_unit_threshold_of_std := exists_factorial_unit_threshold_of_std
      cast := fun _ => rfl
      one := dif_105
      fin := h_arg_11973
      H := Hn
      bound := hH }
  have residue_pair_value_1 : E.uniform_polynomial_criterion (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (exists_factorial_unit_threshold_of_std v 0 0 : ℚ) * 0 + (exists_factorial_unit_threshold_of_std v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.exi_113 (0, 1) := by
    rw [h_loc_13165]
    unfold projective_interpolant
    rw [interpolation_data_estimate E.toData_1 _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (int_109 v).symm)
      (fun v => le_rfl) s₀, h_loc_22657]
    exact E.toData_1.fiber_value_eq_of_criterion residue_pair_value_1
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with h_arg_7996
  have h_loc_21012 : (t' : ℝ) = t := rfl
  have h_ne_zero_978 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [h_loc_21012, NNReal.coe_zero] at this
    linarith
  have exc_101 : 0 < t := by linarith
  set h_loc_15102 : ℕ := ⌈t * ρ₀⌉₊ + 2 with h_arg_6120
  have h_le_665 : t * ρ₀ + 2 ≤ (h_loc_15102 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [h_arg_6120]
    push_cast
    linarith
  have h_loc_1793 : (h_loc_15102 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [h_arg_6120]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht h_le_1312
    linarith
  have exists_square_parameter_configuration : ∀ a, (t' • u).step a = u.step (a / t) := fun a => Mri_100.smul_step_bounds h_ne_zero_978 u a
  have hlo : ∀ v a, ((t' • u).represents_ultralimit_scalar_action (-(h_loc_15102 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [Mri_100.shift_step, exists_square_parameter_configuration]
    refine le_trans (u.anti ?_) (le_trans (h_le_5966 v (a + 2)).1 ((h_arg_5896 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) exc_101.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).represents_ultralimit_scalar_action (h_loc_15102 : ℝ)).step a := by
    intro v a
    rw [Mri_100.shift_step, exists_square_parameter_configuration]
    refine le_trans ((h_arg_5896 v) a).2 (le_trans (h_le_5966 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) exc_101.le
  have h_lt_44 := filtration_level_lower_estimate d hk E residue_pair_value_1 (u := t' • u) (R := t * h_loc_7156) (ρ := h_loc_15102) (by rw [h_arg_6120]; omega)
    (transform_polynomial_pair.smul t') (hu.smul t') hlo hhi
  have h_loc_5617 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_6175
  have h_loc_3766 : (1 : ℝ) ≤ h_loc_15102 := by linarith [mul_pos exc_101 (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine h_lt_44.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_loc_5154 v
    have h_loc_15566 : (k : ℝ) * h_loc_15102 ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * h_loc_15102 ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left h_loc_1793 matrix_comparison_of_local_data.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * h_loc_15102) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * h_loc_15102) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * h_loc_15102) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * h_loc_15102 := by positivity
        calc ((k : ℝ) * h_loc_15102) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 h_loc_15566 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * h_loc_7156 + 4 * h_loc_15102) * Real.log (24 * k * h_loc_15102) ≤
        80 * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * h_loc_15102 := by positivity
      have h_loc_12726 : Real.log (24 * k * h_loc_15102) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have hle_124 : 0 ≤ Real.log (24 * k * h_loc_15102) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) h_loc_3766
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * h_loc_7156 + 4 * h_loc_15102) := by positivity
      have hb : (k : ℝ) * (t * h_loc_7156 + 4 * h_loc_15102) ≤ k * t * (h_loc_7156 + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * h_loc_7156 + 4 * h_loc_15102) * Real.log (24 * k * h_loc_15102)
          = 80 * ((k : ℝ) * (t * h_loc_7156 + 4 * h_loc_15102)) * Real.log (24 * k * h_loc_15102) := by ring
        _ ≤ 80 * (k * t * (h_loc_7156 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) h_loc_12726 hle_124 (by positivity)
        _ = 80 * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have h_loc_11669 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [h_loc_4914]
    calc |∑ v, (Z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(Z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [int_109]; exact h_arg_4513 v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, filtration_level_condition x r → r ≤ r' → filtration_level_condition x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have h_loc_23798 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_loc_13186 matrix_comparison_of_local_data.le
  refine ⟨F.exists_maximal_ideal_of_valuation, ⟨h_ne_138.represents_ultralimit_scalar_action _, Mri_100.filtration_invariant_eq_zero (paired_integrals_unit A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (h_loc_8791.represents_ultralimit_scalar_action (-F.mul_volume_ball_le_lintegral_of_circle_average)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.exists_maximal_ideal_of_valuation = d.D F := by simpa [Mri_100.exists_maximal_ideal_of_valuation] using d.density_shift_smul 1 (-F.mul_volume_ball_le_lintegral_of_circle_average) F
    rw [hc]
    exact hDF
  set encard_bounded_polynomial_pairs_le := (Finset.univ : Finset (Fin k × Fin k)).filter (fun valuation_le_pow_of_mem_pow => valuation_le_pow_of_mem_pow.1 ≠ valuation_le_pow_of_mem_pow.2) with h_le_1890
  set cr : Fin k × Fin k → ℤ := fun valuation_le_pow_of_mem_pow => exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.1 0 0 * exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.2 0 1 - exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.1 0 1 * exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.2 0 0 with h_loc_16502
  have hm1 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω encard_bounded_polynomial_pairs_le (fun valuation_le_pow_of_mem_pow => Real.log |(cr valuation_le_pow_of_mem_pow : ℝ)| / ω.Λ)
    (fun valuation_le_pow_of_mem_pow P => ¬ ((P : ℕ) : ℤ) ∣ cr valuation_le_pow_of_mem_pow)
    fun valuation_le_pow_of_mem_pow hvw => PrimeMatrices.eventually_avoid_small_divisors ω (hap (Finset.mem_filter.1 hvw).2)
  have par_101 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω Finset.univ (fun v => Real.log |(exists_factorial_unit_threshold_of_std v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 1) fun v _ => PrimeMatrices.eventually_avoid_small_divisors ω (hoff v)
  have h_ne_zero_650 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_loc_10744
  have hK : 0 < K := by positivity
  have thr_100 := indexed_polynomial_family_parameter_condition.weighted_markov_bound ω eventually_common_zero_condition h_arg_2681 hK (h_arg_7783 ω.S)
  have hm := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hm1 par_101) thr_100
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm ?_ ?_
  · have h_mem_802 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg matrix_comparison_of_local_data.le hlo_118]
    have h_loc_2684 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_le_5324 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_8118 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ valuation_le_pow_of_mem_pow ∈ encard_bounded_polynomial_pairs_le, Real.log |(cr valuation_le_pow_of_mem_pow : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply PrimeMatrices.div_large_scale_le_third hS hδ hΛ
      have hcard : (encard_bounded_polynomial_pairs_le.card : ℝ) ≤ S ^ 2 := by
        have h1 : encard_bounded_polynomial_pairs_le.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (encard_bounded_polynomial_pairs_le.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ valuation_le_pow_of_mem_pow ∈ encard_bounded_polynomial_pairs_le, Real.log |(cr valuation_le_pow_of_mem_pow : ℝ)| ≤ ∑ valuation_le_pow_of_mem_pow ∈ encard_bounded_polynomial_pairs_le, (1 + 2 * S) :=
            Finset.sum_le_sum fun valuation_le_pow_of_mem_pow hvw =>
              (PrimeMatrices.log_abs_minor_le h_le_6175 (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = encard_bounded_polynomial_pairs_le.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(exists_factorial_unit_threshold_of_std v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply PrimeMatrices.div_large_scale_le_third hS hδ hΛ
      calc ∑ v, Real.log |(exists_factorial_unit_threshold_of_std v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (PrimeMatrices.log_abs_entry_le_1 (hH v) (hoff v)).trans exh_100
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right h_mem_802 hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [int_109]
      exact (Finset.sum_le_sum fun v _ => h_loc_5154 v).trans hB
    have h_loc_19733 : (0 : ℝ) < k * R' := mul_pos matrix_comparison_of_local_data h_ne_zero_650
    have h_lt_325 : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) h_loc_19733.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos h_loc_19733
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_loc_19733.le h_loc_2684 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL h_lt_325 (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have h_loc_10910 : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have spe_100 := PrimeMatrices.scale_ratio_le_tenth hS hδ hΛ h_loc_19733 h_loc_2684 hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_loc_4302⟩ eq_zero_of_pairing_vanishes_1 hinj height_bihomogeneous_le s hs hs1 adjoint_conjugate_bracket_coordinates
    have h_loc_3705 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have h_le_3344 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * (0, 1).1 + exists_factorial_unit_threshold_of_std v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set h_loc_21597 : OnePoint (prime_field_alg_closure P) → (A.res P).M.F := fun x => A.map_105 P (z (Function.invFun eq_zero_of_pairing_vanishes_1 x))
      with h_arg_13496
    have h_loc_12379 : ∀ v, h_loc_21597 (eq_zero_of_pairing_vanishes_1 v) = A.map_105 P (Z (nd v)) := fun v => by
      simp only [h_arg_13496, Function.leftInverse_invFun hinj v, int_109]
    have h_loc_9143 := h_arg_11246 P h_loc_3705 h_le_3344 eq_zero_of_pairing_vanishes_1 height_bihomogeneous_le h_loc_21597 h_loc_12379 s (by simp [hs1])
    have hint : finite_point_modification (P : ℕ) (Finset.univ.image eq_zero_of_pairing_vanishes_1) h_loc_21597 s = projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s := by
      unfold projective_interpolant
      refine modification_eq_interpolant (P : ℕ) _ h_loc_21597 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_loc_12379, int_109]
      exact DenseRationalPlaceSystem.bounded_filtration_map_residue P (hzint v)
    have exists_normalized_moment_derivative : dist (A.map_105 P F) (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) ≤ δ := by
      have hlt : 4 * k * R' * eventually_common_zero_condition P < δ ^ 2 := by
        have h := h_loc_4302
        rw [h_loc_10744, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt prime_bound_le.le two_ne_zero
      linarith
    set G := finite_point_modification (P : ℕ) (Finset.univ.image eq_zero_of_pairing_vanishes_1) adjoint_conjugate_bracket_coordinates s with h_loc_7129
    have has_deriv_at_linear_mul_difference : dist (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) G ≤ ∑ v, dist (A.map_105 P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) + 2 * k := by
      rw [← hint]
      refine (dist_finite_modification_le (P : ℕ) _ h_loc_21597 adjoint_conjugate_bracket_coordinates s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (h_loc_21597 (eq_zero_of_pairing_vanishes_1 v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) ≤ ∑ v, (dist (A.map_105 P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_loc_12379, int_109]
            have h1 := dist_map_to_residue_field_le P (z v) (y v)
            have h2 := dist_triangle (A.map_105 P (z v)) (A.map_105 P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v))
            linarith [h_arg_13993 v]
        _ = ∑ v, dist (A.map_105 P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_loc_7082 : G.mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)).mul_volume_ball_le_lintegral_of_circle_average := by
      rw [h_loc_7129, projection_finite_modification, Finset.sum_image fun v _ w _ h => hinj h]
    have h_le_2578 : paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.map_residue_centered]
    calc dist (A.map_105 P F).exists_maximal_ideal_of_valuation G ≤ dist (A.map_105 P F).exists_maximal_ideal_of_valuation G.exists_maximal_ideal_of_valuation + dist G.exists_maximal_ideal_of_valuation G := dist_triangle _ _ _
      _ ≤ dist (A.map_105 P F) G + |G.mul_volume_ball_le_lintegral_of_circle_average| :=
          add_le_add (Mri_100.dist_normalize_le_of_zero h_le_2578 _ _) (le_of_eq (Lift.dist_normalized_eq_abs_shift h_le_2578 G))
      _ ≤ dist (A.map_105 P F) (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) + dist (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) G + |G.mul_volume_ball_le_lintegral_of_circle_average| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_loc_7082]
          linarith

end com_125

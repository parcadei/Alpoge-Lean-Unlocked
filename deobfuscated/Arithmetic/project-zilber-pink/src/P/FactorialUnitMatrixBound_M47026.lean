module
public import P.ExistsWeightApproximation_M98102
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.FiltrationLevelLowerEstimate_M73273
public import P.ExistsFiltrationApproximation_M82896
public import P.EventuallyAvoidSmallDivisors_M72055
public import P.DistNormalizeLeOfZero_M88122
public import P.DistNormalizedEqAbsShift_M03228
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.ReducedProjectiveSndEqZero_M88929
public import P.HouseSubLe_M65918

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem factorial_unit_matrix_bound (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.GeneratedFunctionAlgebra ω)
    (hc : w.extension_set_of_finset ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn : ℕ} (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) (exh_100 : Real.log Hn ≤ S)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 1 ≠ 0) {u : w.W.M.F} (transform_polynomial_pair : w.type_a_weight_parity_condition u) {h_loc_7156 : ℝ} (hu : filtration_level_condition u h_loc_7156) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (h_le_1312 : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (h_le_5966 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.extension_set_of_finset * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.extension_set_of_finset * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.hol_101 δ fun P => ∀ hP : P ∈ w.GermExpressionBound, ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
        (∀ v, matrix_pair_value (w.ι P hP) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P),
        s ∉ Set.range nd → (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 = 0 → ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
          dist (w.dist_le_of_rare_residue_error P x) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.dist_le_of_rare_residue_error P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_1814 : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
  have hlo_118 : 0 ≤ R := PrimeMatrices.filtration_level_nonneg h_le_1814 (hy ⟨0, hk⟩).range
  have h_le_7211 : 0 ≤ h_loc_7156 := PrimeMatrices.filtration_level_nonneg h_le_1814 hu
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have h_mem_842 : (Fintype.card w.D : ℝ) ≤ S := w.card_domain_le_bound.trans hc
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
    fun v => exists_filtration_approximation w (hy v) one_pos h_le_4124
  simp only [mul_one] at h_arg_13993 h_arg_4513 h_arg_5896
  unfold filtration_comparison at h_arg_5896
  have hzint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R' := fun v => PrimeMatrices.bounded_integral_filtration_2 (h_arg_14693 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => GaloisEmbeddings_3.reduced_projective_point (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) with h_arg_6070
  have hnd : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := fun v =>
    GaloisEmbeddings_3.reduced_projective_snd_eq_zero _ (exists_factorial_unit_threshold_of_std v)
  have h_inj_127 : Function.Injective nd := GaloisEmbeddings_3.reduced_projective_injective hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with h_arg_7554
  have int_109 : ∀ v, Z (nd v) = z v := fun v => by simp only [h_arg_7554, Function.leftInverse_invFun h_inj_127 v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with h_arg_13415
  have h_loc_22657 : weighted_atlas_transform.field_range_le_of_ratios_generate s₀ = (0, 1) := rfl
  have h_ne_zero_986 : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * (0, 1).1 + exists_factorial_unit_threshold_of_std v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have h_loc_5617 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_6175
  have log_height_linear_family : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have h_le_3732 : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast h_le_6175
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨h_ne_138, h_loc_8791, h_loc_4914, eventually_common_zero_condition, h_arg_2681, h_arg_7783, h_arg_11246⟩ :=
    uniform_box_estimate w (p := (0, 1)) exists_factorial_unit_threshold_of_std dif_105 hap h_le_6175 hH hcop log_height_linear_family h_le_3732 h_ne_zero_986 nd hnd Z
      (fun v => by rw [int_109]; exact h_arg_11973 v) (fun v => by rw [int_109]; exact hzint v) s₀ (by simp [h_loc_22657])
  set F := projective_interpolant nd Z R' s₀ with h_loc_13165
  let E : w.IntegralUnimodularLifts k :=
    { unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap z R' hzint with
      exists_factorial_unit_threshold_of_std := exists_factorial_unit_threshold_of_std
      cast := fun _ => rfl
      one := dif_105
      fin := h_arg_11973
      H := Hn
      one_le := h_le_6175
      bound := hH }
  have residue_pair_value_1 : E.uniform_polynomial_criterion (0, 1) := by
    have h := coprime_pair_unimodular_family w dif_105 hap hcop h_ne_zero_986 z R' hzint
    simpa using h
  have hFE : F = E.exi_113 (0, 1) := by
    have h := coprime_matrix_estimate w dif_105 hap hcop h_ne_zero_986 (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [int_109]; exact hzint v) (s := s₀) (by simp [h_loc_22657])
    rw [h_loc_13165]
    unfold projective_interpolant
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y₁ v) R'), y₁ = z →
        (unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap y₁ R' h₁).exi_113 (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.exi_113 (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext int_109)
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
  have h_loc_5169 : w.type_a_weight_parity_condition (t' • u) := by
    refine ⟨transform_polynomial_pair.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (exists_square_parameter_configuration a).symm⟩
    · rw [exists_square_parameter_configuration]
      exact transform_polynomial_pair.2 _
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
  have h_lt_44 := filtration_level_lower_estimate w hk E residue_pair_value_1 (u := t' • u) (R := t * h_loc_7156) (ρ := h_loc_15102) (by rw [h_arg_6120]; omega)
    h_loc_5169 (hu.smul t') hlo hhi
  have hDF : w.height_1 F ≤ ∑ v, B v + 4 * w.extension_set_of_finset * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.extension_set_of_finset * (k * t) * (h_loc_7156 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine h_lt_44.trans ?_
    have h1 : ∑ v, w.height_1 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_loc_5154 v
    have h2 := GaloisGroup.interval_scale_product_le (c := w.extension_set_of_finset) (k := (k : ℝ)) (h_loc_7156 := h_loc_7156) (Hn := (Hn : ℝ)) h_loc_15926
      (by exact_mod_cast hk) ht h_le_1312 h_le_7211 h_loc_5617 h_le_665 h_loc_1793
    change _ + w.extension_set_of_finset * ((k : ℝ) * h_loc_15102) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.extension_set_of_finset * k * (t * h_loc_7156 + 4 * h_loc_15102) * Real.log (24 * k * h_loc_15102) ≤ _
    linarith
  have h_loc_11669 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [h_loc_4914]
    calc |∑ v, (Z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(Z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [int_109]; exact h_arg_4513 v
      _ = 2 * k := by simp [mul_comm]
  have h_loc_23798 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_loc_13186 matrix_comparison_of_local_data.le
  refine ⟨F.exists_maximal_ideal_of_valuation, (Ext.IsRat.exists_maximal_ideal_of_valuation h_ne_138 h_loc_8791).mono (by linarith) hDF, ?_⟩
  set encard_bounded_polynomial_pairs_le := (Finset.univ : Finset (Fin k × Fin k)).filter (fun valuation_le_pow_of_mem_pow => valuation_le_pow_of_mem_pow.1 ≠ valuation_le_pow_of_mem_pow.2) with h_le_1890
  set cr : Fin k × Fin k → 𝓞 L := fun valuation_le_pow_of_mem_pow => exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.1 0 0 * exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.2 0 1 - exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.1 0 1 * exists_factorial_unit_threshold_of_std valuation_le_pow_of_mem_pow.2 0 0 with h_loc_16502
  have h_loc_19544 : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω encard_bounded_polynomial_pairs_le (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun valuation_le_pow_of_mem_pow P => ∀ hP : P ∈ w.GermExpressionBound, w.ι P hP (cr valuation_le_pow_of_mem_pow) ≠ 0)
    fun valuation_le_pow_of_mem_pow hvw => w.eventually_residue_ne_zero hω (hap (Finset.mem_filter.1 hvw).2)
      (GaloisGroup.house_minor_le (hH valuation_le_pow_of_mem_pow.1) (hH valuation_le_pow_of_mem_pow.2)) h_loc_19544
  have par_101 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.GermExpressionBound, w.ι P hP (exists_factorial_unit_threshold_of_std v 0 1) ≠ 0) fun v _ => w.eventually_residue_ne_zero hω (hoff v) (hH v 0 1) h_loc_5617
  have h_ne_zero_650 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_loc_10744
  have hK : 0 < K := by positivity
  have thr_100 := w.exceptional_prime_card_bound hω eventually_common_zero_condition h_arg_2681 h_arg_7783 hK
  have hm := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hm1 par_101) thr_100
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hm ?_ ?_
  · have h_mem_802 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg matrix_comparison_of_local_data.le hlo_118]
    have h_loc_2684 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_le_5324 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_8118 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_7256 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_le_8072 : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg h_loc_5617
    have h_loc_5194 : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have h_le_4425 : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg h_loc_19544
    have e1 : ∑ h_arg_12192 ∈ encard_bounded_polynomial_pairs_le, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply PrimeMatrices.div_large_scale_le_third hS hδ hΛ
      have hcard : (encard_bounded_polynomial_pairs_le.card : ℝ) ≤ S ^ 2 := by
        have h1 : encard_bounded_polynomial_pairs_le.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (encard_bounded_polynomial_pairs_le.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (encard_bounded_polynomial_pairs_le.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul h_mem_842 h_loc_5194 h_le_4425 hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply PrimeMatrices.div_large_scale_le_third hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul h_mem_802 (mul_le_mul h_mem_842 exh_100 h_le_8072 hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.height_1 (Z (nd v)) ≤ S := by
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
    have hX : ∑ v, w.height_1 (Z (nd v)) + w.extension_set_of_finset * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_loc_19733.le h_loc_2684 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL h_lt_325 (by positivity)
      have h2 : w.extension_set_of_finset * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have h_le_4965 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_le_7919 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.extension_set_of_finset * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.extension_set_of_finset * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have spe_100 := GaloisGroup.scale_ratio_le_tenth hS hδ hΛ h_loc_19733 h_loc_2684 has_matrix_derivative_at_ratio h_mem_842 hX
    have h_loc_11365 : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.height_1 (Z (nd v)) +
        w.extension_set_of_finset * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [h_loc_10744]
      have eval_product_coeff_relation : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [eval_product_coeff_relation]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact spe_100
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_loc_4302⟩ hP eq_zero_of_pairing_vanishes_1 hinj height_bihomogeneous_le s hs hs1 adjoint_conjugate_bracket_coordinates
    have h_loc_3705 : Pairwise fun v v' => (w.pair_of_node_eq_some P hP).1.ι (exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0) ≠ 0 :=
      fun v v' h_loc_23247 => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_loc_23247⟩) hP
    have h_le_3344 : ∀ v, (w.pair_of_node_eq_some P hP).1.ι (exists_factorial_unit_threshold_of_std v 0 0 * (0, 1).1 + exists_factorial_unit_threshold_of_std v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (exists_factorial_unit_threshold_of_std v 0 0 * (0, 1).1 + exists_factorial_unit_threshold_of_std v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set h_loc_21597 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun x => w.dist_le_of_rare_residue_error P (z (Function.invFun eq_zero_of_pairing_vanishes_1 x))
      with h_arg_13496
    have h_loc_6954 : ∀ v, h_loc_21597 (eq_zero_of_pairing_vanishes_1 v) = w.dist_le_of_rare_residue_error P (z v) := fun v => by
      simp only [h_arg_13496, Function.leftInverse_invFun hinj v]
    have h_loc_12379 : ∀ v, h_loc_21597 (eq_zero_of_pairing_vanishes_1 v) = w.map_105 (w.pair_of_node_eq_some P hP) (Z (nd v)) := fun v => by
      rw [h_loc_6954, int_109, w.residue_map_eq_of_prime hP]
    have h_loc_9143 := h_arg_11246 (w.pair_of_node_eq_some P hP) h_loc_3705 h_le_3344 eq_zero_of_pairing_vanishes_1 height_bihomogeneous_le h_loc_21597 h_loc_12379 s
      (by show (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * w.ι P hP 1 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * w.ι P hP 0; rw [hs1]; simp)
    have h_le_7116 : dist (w.map_105 (w.pair_of_node_eq_some P hP) F) (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) ^ 2 ≤
        4 * k * R' * eventually_common_zero_condition (w.pair_of_node_eq_some P hP) := h_loc_9143
    have hint : finite_point_modification (P : ℕ) (Finset.univ.image eq_zero_of_pairing_vanishes_1) h_loc_21597 s = projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s := by
      unfold projective_interpolant
      refine modification_eq_interpolant (P : ℕ) _ h_loc_21597 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_loc_6954]
      exact w.residue_error_mem_filtration hP (hzint v)
    have h_loc_21462 : dist (w.map_105 (w.pair_of_node_eq_some P hP) F) (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) ≤ δ := by
      have hlt : 4 * k * R' * eventually_common_zero_condition (w.pair_of_node_eq_some P hP) < δ ^ 2 := by
        have h := h_loc_4302 hP
        rw [h_loc_10744, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt prime_bound_le.le two_ne_zero
      linarith
    have exists_normalized_moment_derivative : dist (w.dist_le_of_rare_residue_error P F) (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) ≤ δ := by
      rw [w.residue_map_eq_of_prime hP]
      exact h_loc_21462
    set G := finite_point_modification (P : ℕ) (Finset.univ.image eq_zero_of_pairing_vanishes_1) adjoint_conjugate_bracket_coordinates s with h_loc_7129
    have has_deriv_at_linear_mul_difference : dist (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) G ≤ ∑ v, dist (w.dist_le_of_rare_residue_error P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) + 2 * k := by
      rw [← hint]
      refine (dist_finite_modification_le (P : ℕ) _ h_loc_21597 adjoint_conjugate_bracket_coordinates s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (h_loc_21597 (eq_zero_of_pairing_vanishes_1 v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) ≤ ∑ v, (dist (w.dist_le_of_rare_residue_error P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_loc_6954]
            have h1 := w.residue_projection_nonexpansive P (z v) (y v)
            have h2 := dist_triangle (w.dist_le_of_rare_residue_error P (z v)) (w.dist_le_of_rare_residue_error P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v))
            linarith [h_arg_13993 v]
        _ = ∑ v, dist (w.dist_le_of_rare_residue_error P (y v)) (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_loc_7082 : G.mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (adjoint_conjugate_bracket_coordinates (eq_zero_of_pairing_vanishes_1 v)).mul_volume_ball_le_lintegral_of_circle_average := by
      rw [h_loc_7129, projection_finite_modification, Finset.sum_image fun v _ v' _ h => hinj h]
    have h_le_2578 : paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.residue_error_projection_eq P]
    calc dist (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation G ≤ dist (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation G.exists_maximal_ideal_of_valuation + dist G.exists_maximal_ideal_of_valuation G := dist_triangle _ _ _
      _ ≤ dist (w.dist_le_of_rare_residue_error P F) G + |G.mul_volume_ball_le_lintegral_of_circle_average| :=
          add_le_add (Mri_100.dist_normalize_le_of_zero h_le_2578 _ _) (le_of_eq (Lift.dist_normalized_eq_abs_shift h_le_2578 G))
      _ ≤ dist (w.dist_le_of_rare_residue_error P F) (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) + dist (projective_interpolant eq_zero_of_pairing_vanishes_1 h_loc_21597 R' s) G + |G.mul_volume_ball_le_lintegral_of_circle_average| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_loc_7082]
          linarith

end com_125.Field.Quantitative_1

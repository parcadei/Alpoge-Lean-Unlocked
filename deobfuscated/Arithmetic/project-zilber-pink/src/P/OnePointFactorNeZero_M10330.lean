module

public import P.PeriodUniformization_M53389
public import P.DetOneFamilyEstimate_M26220

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}


private theorem one_point_factor_ne_zero {K : Type} [Field K] (s : OnePoint K) : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  | coe a => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]

theorem projective_cross_det_ne_zero {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (weighted_atlas_transform.field_range_le_of_ratios_generate t).2 - (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (weighted_atlas_transform.field_range_le_of_ratios_generate t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [weighted_atlas_transform.field_range_le_of_ratios_generate, sub_eq_zero] using hab

theorem pairwise_distinct_mod_prime {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (P : Nat.Primes) (nd : Fin k → OnePoint (prime_field_alg_closure P))
    (hnd : Function.Injective nd) (height_bihomogeneous_le : ∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0 : ℤ) : prime_field_alg_closure P) = 0 :=
    (CharP.intCast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have dif_105 : ((E.exists_factorial_unit_threshold_of_std v).det : prime_field_alg_closure P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at dif_105
  push_cast at dif_105
  have hx := height_bihomogeneous_le v
  have hy := height_bihomogeneous_le w
  simp only [homogeneous_polynomial_of_coeffs] at hx hy
  set a0 : prime_field_alg_closure P := (E.exists_factorial_unit_threshold_of_std v 0 0 : prime_field_alg_closure P)
  set a1 : prime_field_alg_closure P := (E.exists_factorial_unit_threshold_of_std v 0 1 : prime_field_alg_closure P)
  set exi_122 : prime_field_alg_closure P := (E.exists_factorial_unit_threshold_of_std w 0 0 : prime_field_alg_closure P)
  set evr_100 : prime_field_alg_closure P := (E.exists_factorial_unit_threshold_of_std w 0 1 : prime_field_alg_closure P)
  set x := weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)
  set y := weighted_atlas_transform.field_range_le_of_ratios_generate (nd w)
  have hb : exi_122 ≠ 0 ∨ evr_100 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h_loc_24226 : ((E.exists_factorial_unit_threshold_of_std w).det : prime_field_alg_closure P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at h_loc_24226
    push_cast at h_loc_24226
    have : (E.exists_factorial_unit_threshold_of_std w 0 0 : prime_field_alg_closure P) = 0 := hcon.1
    have : (E.exists_factorial_unit_threshold_of_std w 0 1 : prime_field_alg_closure P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : exi_122 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : evr_100 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := projective_cross_det_ne_zero (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have harnack_imaginary_part : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, harnack_imaginary_part] at dif_105
  simp at dif_105

def unimodular_tuple_degree {k : ℕ} (d : SubspaceDegree A) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) : ℝ :=
  2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons))

open Classical in
theorem vanishing_of_ratio_condition (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (prime_field_alg_closure P)), Function.Injective nd →
      (∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.map_105 P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : ℚ × ℚ), p ≠ 0 →
        isi_100 ((E.h A.mass).exi_113 p) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.hol_101 (2 * unimodular_tuple_degree d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.map_105 P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : ℚ × ℚ), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ isi_100 ((E.h A.mass).exi_113 p) ^ 2 + 1 := by
  obtain ⟨eventually_common_zero_condition, h_arg_2681, hsum, h_loc_10644⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (prime_field_alg_closure P)), Function.Injective nd →
      (∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.map_105 P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : ℚ × ℚ), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = isi_100 ((E.h A.mass).exi_113 p) ^ 2 + 2 * eventually_common_zero_condition P := by
    intro P nd hnd height_bihomogeneous_le z hz s p hp
    obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P (pairwise_distinct_mod_prime E P nd hnd height_bihomogeneous_le)
    have h1 : finite_point_modification (P : ℕ) (Finset.univ.image nd) z s = E'.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) := by
      refine finite_point_modification_eq_data (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := height_bihomogeneous_le v
        simp only [homogeneous_polynomial_of_coeffs] at this
        simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, cast_int_matrix, Matrix.map_apply]
        exact this
      · intro v; rw [hle_121.2.1 v, hz v]
    rw [h1]
    exact (h_loc_10644 P E' hle_121).1 p (weighted_atlas_transform.field_range_le_of_ratios_generate s) hp (one_point_factor_ne_zero s)
  refine ⟨fun P nd hnd height_bihomogeneous_le z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd height_bihomogeneous_le z hz s p hp]
    linarith [h_arg_2681 P]
  · unfold indexed_polynomial_family_parameter_condition.hol_101
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ (z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.map_105 P (E.z v)) → ∀ (s : OnePoint (prime_field_alg_closure P)) (p : ℚ × ℚ), p ≠ 0 →
        isi_100 (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ isi_100 ((E.h A.mass).exi_113 p) ^ 2 + 1 with hF
    have h_loc_15676 : ∀ P ∈ F, 1 < 2 * eventually_common_zero_condition P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd height_bihomogeneous_le z hz s p hp
      rw [key P nd hnd height_bihomogeneous_le z hz s p hp]
      linarith
    have hΛ := ω.lambda_pos
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * eventually_common_zero_condition P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.weighted_value_le_log_bound P hS
            _ ≤ 2 * eventually_common_zero_condition P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [h_loc_15676 P hP]
      _ = 2 * (∑ P ∈ F, eventually_common_zero_condition P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * unimodular_tuple_degree d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold unimodular_tuple_degree
          linarith


end com_125

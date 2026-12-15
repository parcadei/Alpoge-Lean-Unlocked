module

public import P.LogarithmicRadiusEstimate_M02258
public import P.ExistsThetaMemMulWithSmulIdentity_M93352
public import P.ArithmeticCompatibilityOfThreeComparis_M89657
public import P.ExistsEqOfMixedMoments_M78848
public import P.Tower_M97999
public import P.LogTwoLeLogProduct_M64505

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem log_integral_reciprocal_bound {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + scaled_observable_preserves_invariant_tensors (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) +
        3 * scaled_observable_preserves_invariant_tensors ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have h_le_4618 : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast h_le_4618
  have h_loc_21318 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have h_loc_16202 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have h_loc_24386 : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := log_double_product_le (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := IntegralMatrices.log_bound_of_le_sq (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have dot_product_singleton_words := IntegralMatrices.log_bound_of_le_sq (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have ad_cube_apply_eq_ad_apply := IntegralMatrices.log_bound_of_le_sq (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have h_loc_11313 : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans exc_100 hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have bracket_quadratic_form_le : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_loc_11313
    linarith
  have definable_formula_exists_arrays : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_loc_11313
    linarith
  have eva_104 : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have exists_homogeneous_specialization : 160 * (R₀ : ℝ) ^ 2 * X + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at dot_product_singleton_words; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX h_loc_24386 (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left exists_homogeneous_specialization (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have definable_exists_finite_coefficient_data : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this h_loc_11313
    linarith
  push_cast at m1 ad_cube_apply_eq_ad_apply
  nlinarith

theorem rational_matrix_weight_of_bounded_filtration {C : ℝ} (hC : 777 ≤ C) : d.prime_measure_condition_10 C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : IntegralMatrices.CoprimeSumHypotheses a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have h_loc_4634 := h.arithmetic_compatibility_of_three_comparisons
  have h_loc_7024 := h.valuation_bound_eq_triple
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have harnack_imaginary_part : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have h_loc_8439 : weighted_atlas_transform.is_bounded_integral_filtration (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have h_loc_12558 := PrimeMatrixFamilies.exists_logarithmic_error_bound d (hfin 0) h_loc_8439 hca
  have exh_100 : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [exh_100] at h_loc_12558
  have hb := h.rank_preserving_evaluation_bound d h_loc_12558
  have hab' := h.exists_field_extension_of_integral d (prime_measure_hypothesis_of_two_hundred_le d (le_refl 200))
  have hg := PrimeMatrixMethods.local_divisor_weight_lower_bound h.prime_power_modulus_comparison d ν (show 2 * h.prime_power_modulus_comparison.arithmetic_compatibility_of_three_comparisons ≤ 2 * E.arithmetic_compatibility_of_three_comparisons by rw [h_loc_7024, h_loc_4634]; omega)
  have hH : h.prime_power_modulus_comparison.H = 1 := rfl
  have h3 : ∑ v, -d.local_divisor_weight ν (h.prime_power_modulus_comparison.z v) = -(d.local_divisor_weight ν (E.z 0) + d.local_divisor_weight ν (E.z 1) + d.local_divisor_weight ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := log_integral_reciprocal_bound hR₀ hR₁ h_loc_4634
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have h_loc_1883 : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 3 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) = ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have intermediate_field_matrix_2 := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end com_125.EquivariantRadialContraction

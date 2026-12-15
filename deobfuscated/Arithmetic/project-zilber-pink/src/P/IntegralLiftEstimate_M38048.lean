module
public import P.GaloisScaleData_M64671
import P.OnePointFactorNeZero_M98421
import P.SupportLowerUpperBounds_M78575
import P.ExistsMaximalIdealOfValuation_M25131
import P.PrimePowerBoundsEq_M87313
import P.HomogeneousSpanEqCoreRelation_M00286

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisConjugates_2

private theorem exists_incidence_integer (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, weighted_incidence_operator ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨-c, by simp [weighted_incidence_operator], by simp⟩
  · exact ⟨0, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩

private theorem house_int_cast_2 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def integral_lifts_of_parity (w : FlatUltrafilterModel L) {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) (hk : 1 ≤ k) :
    w.IntegralUnimodularLifts k where
  toData_1 := D
  exists_factorial_unit_threshold_of_std v := weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [weighted_incidence_operator, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := exists_incidence_integer (L := L) (cN v) i l
    rw [hx, house_int_cast_2]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

private theorem integral_lift_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {k : ℕ} (E : w.IntegralUnimodularLifts k) {T R B : ℝ} (hT : 100 ≤ T) (hk : 3 ≤ k)
    (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (E.R v : ℝ) ≤ R) (hD : ∀ v, w.height_1 (E.z v) ≤ B)
    (extension_size_le : w.extension_set_of_finset ≤ T) (h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T) (h_le_121 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2))
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_le_957 : 500 ≤ X := by rw [hX]; nlinarith only [matrix_comparison_of_local_data, hS]
  have h_loc_866 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have h_le_169 : T ≤ X := by
    have := h_loc_866 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, matrix_comparison_of_local_data, hT]
  have h_loc_312 : (k : ℝ) ≤ X := by
    have := h_loc_866 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_loc_21076 : (0 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := Nat.cast_nonneg _
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ X := by
    have h1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R := by
      unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
      push_cast
      calc ∑ v, (E.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (h_loc_866 R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have h_loc_22387 : ∑ v, w.height_1 (E.z v) ≤ X := by
    have h1 : ∑ v, w.height_1 (E.z v) ≤ k * B := by
      calc ∑ v, w.height_1 (E.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (h_loc_866 B hB0 (by linarith only [hR1, hT]))
  have hle_101 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_le_6254 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [hle_101]) h_le_121
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_169 2
    linarith only [h1, h2, h3, h_loc_312]
  have h_loc_173 : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) := by
    rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by
        have : 0 < E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hle_101])
  have h_loc_21703 : Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hle_101])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, h_le_6254, h_loc_4634, h_le_957]
  have h_loc_24386 : 0 ≤ X := by linarith only [h_le_957]
  have h_ne_zero_861 : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) := by positivity
  have hA : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_loc_21703 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_loc_21076 h_loc_4634 2) (by positivity))
  have h_loc_24499 : w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right extension_size_le h_ne_zero_861
    have h2 := mul_le_mul h_le_169 (show (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) h_ne_zero_861 h_loc_24386
    linarith only [h1, h2]
  have hI : ∑ v, w.height_1 (E.z v) + w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [h_loc_24499, h_loc_22387]
  have hE : unimodular_tuple_degree w E = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v, w.height_1 (E.z v) +
      w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ))) := rfl
  have hB1 : unimodular_tuple_degree w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 2 * X by linarith only [h_loc_4634])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have h_loc_5487 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have submodule_independence : (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 h_loc_5487).trans
      (mul_le_mul_of_nonneg_right (h_ne_zero_817.trans h_le_169) (by positivity))
  have h_le_1033 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_loc_3245 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_loc_3245, h_le_957]
  have h_le_4963 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
  rw [div_le_iff₀ ω.lambda_pos]
  linarith only [submodule_independence, h_le_1033, h_le_4963, hΛ]

end GaloisConjugates_2

variable {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

open Classical in
theorem residue_count_difference_le (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D) :
    (k : ℝ) ^ 2 * family_scale n b - 2 * k * profile_comparison_1 n (b (none, scaled_pair_sum)) (b (some (.inr j), scaled_pair_sum)) -
        residue_count_bound pair_indexed_matrix T h_arg_6757 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := le_trans (w.lie_word_height_nonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have h_mem_1318 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_loc_5487 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, h_mem_1318, h_loc_5487]
  have h_loc_21967 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_mem_2316 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [h_loc_21967, mul_comm]
    exact hI.hcard
  set E := GaloisConjugates_2.integral_lifts_of_parity w cN D hI.hg hI.hfin (by omega) with h_loc_18443
  have h_le_121 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hI.exh_100 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have h_loc_16384 : 2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ ≤ 1 / 4 :=
    GaloisConjugates_2.integral_lift_estimate w E hT hk (by nlinarith only [hI.quadratic_scale_le_radius]) hB0 hI.hR hI.hD hI.extension_size_le h_ne_zero_817 h_le_121 hI.hΛ
  have h_loc_23652 := ω.holds_outside_small_exception_finset (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.outside_exceptional_primes v
  have h_loc_13512 : ε + ∑ _v : Fin k, ε + 2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, h_loc_16384, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_loc_16384, h0]
  obtain ⟨P, h_loc_14536, ⟨hinj, h_arg_8653⟩, h_arg_1036⟩ :=
    indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hI.residue_injective_outside_exception h_loc_23652)
      (com_125.Field.Quantitative_1.vanishing_of_ratio_condition w ω hI.hω E).2) h_loc_13512
  have h_mem_368 : P ∈ w.GermExpressionBound := hI.hω (Finset.mem_coe.2 h_loc_14536)
  have h_le_1176 : 7 ≤ (P : ℕ) := ω.seven_le_mem P h_loc_14536
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨h_loc_18442, h_loc_13119⟩ := hI.exists_residue_coordinates P h_loc_14536
  have h_le_3985 : 0 ≤ e₁ :=
    le_trans dist_nonneg (h_arg_8653 ⟨0, by omega⟩ (Finset.mem_univ _) h_loc_18442 h_loc_13119)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_loc_17467
  have h_inj_67 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have h_loc_22079 : N'.card = k := by
    rw [h_loc_17467, Finset.card_image_of_injective _ h_inj_67]
    simp
  have h_loc_1127 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_loc_14536)⟩
  have h_loc_4403 := support_lower_upper_bounds (w.sys P h_le_1176) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) w.exists_int_of_linear_tests (by linarith only [hT]) (hI.hn P h_loc_14536)
    (by simp) h_mem_2316 hI.hb hI.weight_le h_loc_1127 hI.hint (by simp [h_loc_17467]) (by rw [h_loc_22079]; exact hk)
    (by rw [h_loc_22079]; exact hI.weight_difference_bound) (by linarith only [hI.hundred_le_matrix_index]) h_loc_18442 (by convert h_loc_13119.1)
  obtain ⟨hcong, hnorm, h_loc_11649, -⟩ := h_loc_4403
  set x := residue_pair_measure_1 (w.sys P h_le_1176) n b h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) with h_arg_1444
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (prime_field_alg_closure P) := Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)
  let nd : Fin k → OnePoint (prime_field_alg_closure P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp h_inj_67
  have height_bihomogeneous_le : ∀ v, matrix_pair_value (w.ι P h_mem_368) (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [nd, ρ, Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, matrix_pair_value, weighted_atlas_transform.field_range_le_of_ratios_generate, h_loc_18443, GaloisConjugates_2.integral_lifts_of_parity, weighted_incidence_operator]
  let z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := Function.extend nd (fun v => w.dist_le_of_rare_residue_error P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.dist_le_of_rare_residue_error P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [h_loc_17467, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_le_5602 := h_arg_1036 h_mem_368 nd hnd height_bihomogeneous_le z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at h_le_5602
  let zc : OnePoint (prime_field_alg_closure P) → (w.core P).W'.M.F := fun t => projective_weighted_value x (Function.invFun ρ t)
  let z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun t => (w.core P).exi_102 (zc t)
  have h_loc_2524 : ∀ v, z' (nd v) = (w.core P).exi_102 (x (cN v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).exi_102 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_loc_24752 : ∀ v, z' (nd v) = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [h_loc_2524, com_125.FlatUltrafilterModel.homogeneous_span_eq_core_relation w.exists_derivation_over_algebraic_extension P h_le_1176]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith only [hI.hundred_le_matrix_index]
  have adj_101 : 0 ≤ T := by linarith only [hT]
  have hx0 : isi_100 (x 0) ≤ pair_indexed_matrix * T := by
    have hF : (fun o α => row_transvection h_loc_18442 ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => h_loc_18442 α o := by
      funext o α
      simp [row_transvection]
    have h1 := Cone.uniform_family_integral_bound (w.sys P h_le_1176) hI.hb (ϱ := pair_indexed_matrix.toNNReal) (F := fun o α => h_loc_18442 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_le_3142).2 (hI.weight_le α 0 μ)) (by convert h_loc_13119.1)
    have h_loc_24277 : x 0 = Cone.homogeneous_mem_span_of_degree_gt (w.sys P h_le_1176) n b fun o α => h_loc_18442 α o := by
      rw [h_arg_1444, residue_pair_measure_1, hF]
    rw [h_loc_24277]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_le_3142]
    refine mul_le_mul_of_nonneg_left ?_ h_le_3142
    have h_le_110 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_mem_2316 (hI.hn P h_loc_14536) h_le_110 adj_101
      _ = T := Real.sqrt_mul_self adj_101
  have hxs : ∀ s, isi_100 (x s) ≤ pair_indexed_matrix * T := by
    intro s
    have e : isi_100 (x s) = isi_100 (x 0) :=
      (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have triple_fst_le_card_mul : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) ≤ k * (pair_indexed_matrix * T) := by
    have h1 := dist_finite_modification_le (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [finite_point_modification_zero] at h1
    calc isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) = dist (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, pair_indexed_matrix * T := Finset.sum_le_sum fun v _ => by
          rw [h_loc_2524]
          show isi_100 _ ≤ _
          rw [((w.core P).preserves_pairing_and_invariant (x (cN v)) 0).2]
          exact hxs _
      _ = k * (pair_indexed_matrix * T) := by simp
  have hdist : dist (finite_point_modification (P : ℕ) (N'.map ρ) z s0) (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := dist_finite_modification_le _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, h_loc_24752 v]
          exact h_arg_8653 v (Finset.mem_univ _) h_loc_18442 h_loc_13119
      _ = k * e₁ := by simp
  have height_embedding_eq : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) =
      isi_100 (Ari_102.PrimeLocalAnalysis.real_place_factor (P : ℕ) N' (projective_weighted_value x) OnePoint.infty) := by
    have hhom : finite_point_modification (P : ℕ) (N'.map ρ) z' s0 = (w.core P).exi_102 (finite_point_modification (P : ℕ) (N'.map ρ) zc s0) :=
      measure_hom_of_singleton_bounds (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).eta_100 Unit)
    rw [hhom, ((w.core P).preserves_pairing_and_invariant _ 0).2]
    rfl
  have h_le_7064 := (prime_power_bounds_eq (p := (P : ℕ)) w.exists_int_of_linear_tests b hI.hb h_loc_1127).1
  have h_le_6322 := projective_pairing_eq_of_support (p := (P : ℕ)) w.exists_int_of_linear_tests (b ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
    (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) (hI.hb _) (hI.hb _) (h_loc_1127 _) (h_loc_1127 _)
  have hlo_101 : 0 ≤ residue_error_bound pair_indexed_matrix T h_arg_6757 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold residue_error_bound exists_uniform_approximation_exponent
    positivity
  have hL : (k : ℝ) ^ 2 * family_scale n b - 2 * k * profile_comparison_1 n (b ((none : Option (σ₀ ⊕ σ₁)), scaled_pair_sum))
      (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_pair_sum)) ≤ isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := h_loc_11649 OnePoint.infty
    rw [h_loc_22079, h_le_7064, h_le_6322, ← height_embedding_eq] at h
    exact h
  have h_loc_4509 : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 + 1 := h_le_5602
  have ha0 : 0 ≤ isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) := matrix_norm_nonneg _
  have period_pairing_add_left_1 : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) ≤ isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) (finite_point_modification (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) = dist (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z s0) = dist (finite_point_modification (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) (finite_point_modification (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have pullback_vector_eq : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) h_le_3985
  have hsq : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [period_pairing_add_left_1]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) * (isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z s0))]
  have h_loc_20661 : isi_100 (finite_point_modification (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (pair_indexed_matrix * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right triple_fst_le_card_mul pullback_vector_eq
  have hpos : 0 ≤ (k : ℝ) ^ 2 * pair_indexed_matrix * T * (98 * e₁ + 300) := by positivity
  have h_lt_64 : 0 ≤ pair_indexed_matrix ^ 2 * T := by positivity
  unfold residue_count_bound
  linarith only [hL, hsq, h_loc_20661, h_loc_4509, hlo_101, hpos, h_lt_64]

end com_125.Field.Quantitative_1


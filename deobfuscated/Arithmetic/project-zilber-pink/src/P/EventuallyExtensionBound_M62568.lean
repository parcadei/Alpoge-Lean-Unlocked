module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsUniformIntegralHeightBound_M74494
public import P.WeightParityTransform_M27182
public import P.EventuallyExtensionBound_M17377
public import P.UnimodularLiftHouseBound_M20845
public import P.LogHeightLeTripleLog_M54636

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem exists_log_threshold_1 : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.measure_scale_condition_2 extension_set_of_finset := by
  obtain ⟨c₀, hc₀⟩ := AdelicHeight.exists_uniform_integral_height_bound h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun extension_set_of_finset extension_size_le => ?_⟩
  have base : ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k), E.uniform_polynomial_criterion (0, 1) → h.height_1 (E.exi_113 (0, 1)) ≤
      ∑ v, h.height_1 (E.z v) + max c₀ 0 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) := Real.log_nonneg (by nlinarith [E.arithmetic_compatibility_of_three_comparisons.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.arithmetic_compatibility_of_three_comparisons : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_loc_4634 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := E.arithmetic_compatibility_of_three_comparisons.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨AdelicHeight.weight_parity_transform h E hs, ?_⟩, fun p hp hoff => ⟨AdelicHeight.weight_parity_transform h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_arg_3359
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have h_loc_15429 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have h_loc_576 : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) = ((E.exists_factorial_unit_threshold_of_std v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.exists_factorial_unit_threshold_of_std v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_loc_15429 0 j
      have g2 := h_loc_15429 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have power_growth_estimate_of_le_pow := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.exists_factorial_unit_threshold_of_std v i 0 : 𝓞 L) : L)
      have dot_product_singleton_words := NumberField.house_nonneg ((E.exists_factorial_unit_threshold_of_std v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 power_growth_estimate_of_le_pow (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have h_lt_1087 : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_loc_576 v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have h_loc_8203 : E.uniform_polynomial_criterion (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (AdelicHeight.move h E γ hγ H' h_lt_1087 hb) (AdelicHeight.unimodular_lift_house_bound E γ hγ H' h_lt_1087 hb h_loc_8203)
    rw [AdelicHeight.move_polynomial_criterion E γ hγ H' h_lt_1087 hb h_loc_8203, hcol, AdelicHeight.move_z, AdelicHeight.move_preserves_valuation_bound,
      AdelicHeight.move_height_eq] at key
    have exh_100 := AdelicHeight.log_height_le_triple_log (H' := (H' : ℝ)) (b := (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast h_lt_1087)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left exh_100 (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≤
        extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right extension_size_le hsq) hl
    nlinarith
  ·
    obtain ⟨h_arg_3117, hei_103, h_loc_5274, dif_105, noe_100⟩ := AdelicHeight.exists_bounded_unimodular_completion hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have analytic_polynomial_condition_of_special_linear : p.2 = 0 := by omega
      rw [ha, analytic_polynomial_condition_of_special_linear] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := h_arg_3117.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix h_arg_3117 from rfl, ← RingHom.map_det, dif_105, map_one]
    have h_loc_15429 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := noe_100 i j
      have e : ((γ i j : 𝓞 L) : L) = ((h_arg_3117 i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have h_loc_576 : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) = ((E.exists_factorial_unit_threshold_of_std v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.exists_factorial_unit_threshold_of_std v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_loc_15429 0 j
      have g2 := h_loc_15429 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have power_growth_estimate_of_le_pow := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.exists_factorial_unit_threshold_of_std v i 0 : 𝓞 L) : L)
      have first_period_eq : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 power_growth_estimate_of_le_pow (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have h_lt_1087 : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_loc_576 v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, hei_103, h_loc_5274]
    have h_loc_8203 : E.uniform_polynomial_criterion (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (AdelicHeight.move h E γ hγ H' h_lt_1087 hb) (AdelicHeight.unimodular_lift_house_bound E γ hγ H' h_lt_1087 hb h_loc_8203)
    rw [AdelicHeight.move_polynomial_criterion E γ hγ H' h_lt_1087 hb h_loc_8203, hcol, AdelicHeight.move_z, AdelicHeight.move_preserves_valuation_bound,
      AdelicHeight.move_height_eq] at key
    have h_loc_21332 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have exh_100 := AdelicHeight.log_product_height_le_log_sum (b := (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) hH h_loc_21332 (by linarith)
    have h_loc_19600 : Ari_102.ht p = Real.log M := by simp [Ari_102.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg h_loc_21332)
    have t1 := mul_le_mul_of_nonneg_left exh_100 (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right extension_size_le hsq) hl
    rw [h_loc_19600]
    nlinarith

theorem eventually_extension_bound : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.extension_bound extension_set_of_finset :=
  AdelicHeight.eventually_extension_bound h

end MaskedCoefficientBounds

end com_125.Field

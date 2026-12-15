module
public import P.BaseChangeCompatibility_M95510
public import P.LogarithmicParameterBound_M16674

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.AdelicMeasure_11
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

private lemma weighted_sequence_term_le {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    RealMeasure_1.weighted_sequence_term g om i ≤ S := by
  unfold RealMeasure_1.weighted_sequence_term
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_function_adjusted_bound {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (h_le_3720 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (function_adjusted_bound γ e om i) := by
  unfold function_adjusted_bound RealMeasure_1.function_adjusted_bound RealMeasure_1.weighted_sequence_term
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (h_le_3720.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_adjusted_scale_bound {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (adjusted_scale_bound e om i) := by
  unfold adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem measurable_weight_estimate_1 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ}
    {n : ℕ} {V : Fin 2 → characteristic_locus → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : nonnegative_function_family_bound i₀ om) (h_lt_1047 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w.SublatticeShiftAndTailConditions ω S n (fun _ => ![om, om]) V) :
    w.SublatticeShiftAndTailConditions ω S n (fun _ => ![function_adjusted_bound γ e om, adjusted_scale_bound e om]) V := by
  obtain ⟨hmeas, -, hanti, house_zero_2⟩ := hom
  have hS1 : 1 ≤ S := by have := h_lt_1047 0 0; have := (om 0 0).2; linarith
  have h_le_8419 : ∀ i μ, (function_adjusted_bound γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold function_adjusted_bound RealMeasure_1.function_adjusted_bound
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := weighted_sequence_term_le (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => h_lt_1047 j μ) i
    have h2 := h_lt_1047 i μ
    linarith
  have h_loc_16465 : ∀ i μ, (adjusted_scale_bound e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := h_lt_1047 i μ
    have h2 := h_lt_1047 (i + 1) μ
    linarith
  have hX : nonnegative_function_family_bound n (function_adjusted_bound γ e om) := by
    refine ⟨measurable_function_adjusted_bound h_le_3720 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_le_8419 m μ
    · unfold function_adjusted_bound RealMeasure_1.function_adjusted_bound
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : RealMeasure_1.weighted_sequence_term (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [RealMeasure_1.weighted_sequence_term]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ RealMeasure_1.weighted_sequence_term (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold RealMeasure_1.weighted_sequence_term
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have map_zeta_ratio_inv_action := house_zero_2 m (by omega)
      have determinant_product_equations_of_fintype := house_zero_2 (m - 1) (by omega)
      simp [function_adjusted_bound, RealMeasure_1.function_adjusted_bound, RealMeasure_1.weighted_sequence_term, hm0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, he₀]
  have hY : nonnegative_function_family_bound n (adjusted_scale_bound e om) := by
    refine ⟨measurable_adjusted_scale_bound hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_loc_16465 m μ
    · unfold adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have map_zeta_ratio_inv_action := house_zero_2 m (by omega)
      have determinant_product_equations_of_fintype := house_zero_2 (m + 1) (by omega)
      simp [adjusted_scale_bound, RealMeasure_1.adjusted_scale_bound, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P h_loc_14536 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P h_loc_14536
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact h_le_8419 m μ
    · exact h_loc_16465 m μ

theorem scale_parameter_bound {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (h_mem_621 : c ≤ S) (hG : 1 ≤ G)
    (h_le_7296 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_loc_10511 : σ ≤ S) (homogeneous_pred : 1 ≤ lam) (h_loc_5706 : lam ≤ G) (h_le_7006 : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_le_7738 : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_lt_325 : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) h_loc_5706
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t1 : 2 * (σ + 1) ≤ 2 * S + 2 := by linarith
  have t2 : 40 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_le_7296 h_le_7738 (by positivity)
  have matrix_submodule_bound_combined : (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul hC hL' h_lt_325 (by positivity)
  have integral_polynomial_data_1 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_8400 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2 : 40 * (4 * S ^ 3) * S = 160 * S ^ 4 := by ring
  have spe_100 : (17 * S ^ 3) * (202 * S ^ 2) = 3434 * S ^ 5 := by ring
  have h_loc_24386 : 0 ≤ 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
    have : 0 ≤ 40 * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_le_7738
    have : 0 ≤ (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := mul_nonneg (by positivity) h_lt_325
    linarith
  have hX : 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 4000 * S ^ 5 := by nlinarith
  have h_loc_19667 : (4000 : ℝ) ≤ S ^ 24 := by
    calc (4000 : ℝ) ≤ 100 ^ 24 := by norm_num
      _ ≤ S ^ 24 := pow_le_pow_left₀ (by norm_num) hS 24
  have key : S * (4000 * S ^ 5) ≤ S ^ 30 := by
    have e : S ^ 30 = S ^ 6 * S ^ 24 := by ring
    have e' : S * (4000 * S ^ 5) = S ^ 6 * 4000 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left h_loc_19667 (by positivity)
  have e : 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) = c * (2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀)) := by ring
  rw [e]
  calc _ ≤ S * (4000 * S ^ 5) := mul_le_mul h_mem_621 hX h_loc_24386 hS0.le
    _ ≤ S ^ 30 := key

theorem scale_separation_estimate {S G σ lam ρ₀ B c : ℝ} (hS : 100 ≤ S) (h_loc_22808 : S ^ 50 ≤ G) (h_le_7296 : Real.log G ≤ S)
    (hσ : 1 ≤ σ) (h_loc_10511 : σ ≤ S) (hc0 : 0 ≤ c) (h_mem_621 : c ≤ S) (h_le_6593 : 0 ≤ lam) (h_loc_5706 : lam ≤ G)
    (h_le_858 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B) (hB : B ≤ G) :
    lam * (B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have h_loc_10910 : 100 * S ≤ S ^ 2 := by nlinarith
  have h_le_5725 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_loc_22808
  have h_le_8032 : 200 * S ^ 5 ≤ S ^ 10 := by
    have e : S ^ 10 = S ^ 5 * S ^ 5 := by ring
    have h5 : (200 : ℝ) ≤ S ^ 5 := by
      calc (200 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have continuous_matrix_eq : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_loc_22808
  have h_le_50 : (100 : ℝ) ≤ G := le_trans (le_trans hS (le_self_pow₀ hS1 (by norm_num))) h_loc_22808
  have h_le_7738 : 0 ≤ Real.log G := Real.log_nonneg continuous_matrix_eq
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have t1 : 2 * c * (σ + 1) ≤ 2 * S * (S + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have t2 : 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * S * (4 * S ^ 3) * S :=
    mul_le_mul (mul_le_mul (by linarith) hA (by positivity) (by positivity)) h_le_7296 h_le_7738 (by positivity)
  have integral_polynomial_data_1 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have root_relations : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_8400 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have e2 : 2 * S * (S + 1) = 2 * S ^ 2 + 2 * S := by ring
  have spe_100 : 40 * S * (4 * S ^ 3) * S = 160 * S ^ 5 := by ring
  have hB' : B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by nlinarith
  have h_le_288 : 0 ≤ B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := by
    have : 0 ≤ 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_le_7738
    have : 0 ≤ 2 * c * (σ + 1) := by positivity
    linarith
  have e : G ^ 3 = G * G ^ 2 := by ring
  rw [e]
  exact mul_le_mul h_loc_5706 hB' h_le_288 (by linarith)

end com_125.Field.Quantitative_1.AdelicMeasure_11

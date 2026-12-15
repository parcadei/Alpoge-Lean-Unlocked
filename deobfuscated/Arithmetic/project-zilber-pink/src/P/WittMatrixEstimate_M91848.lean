module
public import P.LocalSplitCoordinates_M51206
public import P.WeightedFiberEstimateOfEntropy_M11483

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.ArithmeticDistribution_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

theorem witt_matrix_estimate (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair} (hX : siegel_uniformization_1 fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.ultrascale.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.ultrascale.T) ^ (c₁ + 2) ∧
      w.WeightedFiberEstimate (witt_lift_matrix_condition w.W fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) (D.ultrascale.T ^ (c₁ + 110)) B₁
        (D.ultrascale.T ^ 20)⁻¹ ∧
      w.WeightedFiberEstimate (witt_lift_matrix_condition w.W fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)) (D.ultrascale.T ^ (c₁ + 110)) B₁
        (D.ultrascale.T ^ 20)⁻¹ ∧
      w.WeightedFiberEstimate ((⌈D.ultrascale.T ^ 10⌉₊ : ℝ).toNNReal • D.section_coordinate_condition X) (D.ultrascale.T ^ (c₁ + 110)) B₂ (D.ultrascale.T ^ 20)⁻¹ := by
  set T := D.sc.T with h_arg_14208
  set S := D.ultrascale.T with h_loc_17124
  have polynomial_relation_iff : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.modulus_le_two_mul_pow
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.local_valuation_condition_30.2.2.2.2.1
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ pol_110 valuation_condition_of_analytic_hypotheses
  have h_le_7555 : T ≤ S := le_trans (le_self_pow₀ pol_110 (by norm_num)) hTS
  have h_le_1693 : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) polynomial_relation_iff 6
      _ ≤ T ^ k := pow_le_pow_right₀ pol_110 (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.period_index_pos
  have h_le_7064 : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ pol_110
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.period_index_le_exp
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ pol_110 (by omega)
  have extension_size_le : w.extension_set_of_finset ≤ S := by
    have h_lt_1085 : w.extension_set_of_finset ^ 10 ≤ T := D.log_terms_le_fractional_powers.2.2.2
    by_cases h : 1 ≤ w.extension_set_of_finset
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) h_lt_1085) h_le_7555
    · push_neg at h; linarith
  have h_loc_8439 : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ representation_mem_of_pair := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne representation_mem_of_pair)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.card_mul_log_le
  have h_cont_93 : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.card_mul_log_le (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ h_le_7064 (by positivity) (by linarith)) D.valuation_bound_of_transcendental_ratio h_loc_8439 (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have h_le_3843 : Loc (fun o i => X i o) := hX.1
  have h_loc_11947 : observable_relation (fun o (i : κ × Fin D.N) => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have h_loc_23849 : observable_relation (fun o (i : κ × Fin D.N) => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have jet_eval : observable_relation (fun o i => D.split_fiber_coordinates X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [RankOneComparisonData.split_fiber_coordinates, RankOneComparisonData.integral_coordinate_lift, RankOneComparisonData.coordinate_system_data, FlatUltrafilterModel.conjugate_integer_family, hi]
  set e : ℝ := (S ^ 20)⁻¹ with h_arg_13085
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [h_arg_13085, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have h_le_2133 : w.extension_set_of_finset * (S + 1) ≤ S ^ 3 := by
    calc w.extension_set_of_finset * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right extension_size_le (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have h_le_1410 : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have ten_101 : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with h_arg_4263
  have h_le_5827 : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have h_le_2977 : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have h_lt_505 : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, ten_101 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := ten_101 14 (by omega)
  · have hA := weighted_fiber_estimate_of_entropy w (Loc.smooth_curve_pair_function h_le_3843 h_loc_11947) hS1 he0 he1 ((entropy_le_of_observable h_le_3843 h_loc_11947).trans h_cont_93)
    exact FlatUltrafilterModel.WeightedFiberEstimate.mono w hA hrange h_le_2133 le_rfl
  · have hA := weighted_fiber_estimate_of_entropy w (Loc.smooth_curve_pair_function h_le_3843 h_loc_23849) hS1 he0 he1 ((entropy_le_of_observable h_le_3843 h_loc_23849).trans h_cont_93)
    exact FlatUltrafilterModel.WeightedFiberEstimate.mono w hA hrange h_le_2133 le_rfl
  · have h_lt_302 : 0 < e / ρ := div_pos he0 h_lt_505
    have h_le_6191 : e / ρ ≤ 1 := (div_le_one h_lt_505).mpr (he1.trans h_le_5827)
    have hA := FlatUltrafilterModel.WeightedFiberEstimate.smul w
      (weighted_fiber_estimate_of_entropy w (Loc.smooth_curve_pair_function h_le_3843 jet_eval) hS1 h_lt_302 h_le_6191 ((entropy_le_of_observable h_le_3843 jet_eval).trans h_cont_93)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [h_arg_13085]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left h_le_2133 h_lt_505.le
    · exact le_of_eq (by field_simp)

end com_125.Field.Quantitative_1.ArithmeticDistribution_1

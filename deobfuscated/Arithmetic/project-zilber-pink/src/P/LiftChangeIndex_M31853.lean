module
public import P.UltrascaleValuationFamily_M97227

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lift_change_index : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    w.GeneratedFunctionAlgebra sc.ω ∧ w.extension_set_of_finset ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ siegel_uniformization_1 (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → mem_of_coordinate_extension w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, h_loc_16275⟩, h_mem_374⟩ := K.log_terms_le_fractional_powers
  obtain ⟨_, h_loc_22099, h_le_7833⟩ := h_mem_374
  obtain ⟨_, _, h_loc_22088, h_le_6179, -⟩ := h_loc_16275
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_13560 : (100 : ℝ) ≤ measure_eq_2 := K.hundred_le_parameter
  refine ⟨h_loc_22099.generated_algebra_of_ideal_bounds, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.extension_set_of_finset 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans h_le_7833
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans h_loc_22088)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans h_le_6179)
  · exact Loc.comp hG.inherited_identity.1 Prod.snd
  · exact siegel_uniformization_1.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.inherited_identity
  · have hle_120 : measure_eq_2 ^ 2 ≤ sc.G := by
      have h2 : measure_eq_2 ^ 2 ≤ measure_eq_2 ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.cubic_splitting_bound
      rw [K.T_eq] at h3
      linarith
    have hne_106 : (0 : ℝ) ≤ sc.G := (sq_nonneg measure_eq_2).trans hle_120
    have hcard : (Fintype.card (κ → mem_of_coordinate_extension w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact hne_106
    · have h_loc_17721 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have h_le_284 : 0 ≤ Real.log ω :=  Real.log_nonneg h_loc_17721
      obtain ⟨h_ne_zero_368, -, h_le_6758⟩ := hG.paired_bounds.2 (pos α)
      have h_le_8100 := hG.side α
      have adj_101 : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one adj_101]; linarith
          rw [div_le_one adj_101]
          have := sc.linear_count_le_log_cube
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.tau_eq_1
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) he1
      have h_lt_421 : (0 : ℝ) < Alg_100 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_368
      have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ measure_eq_2 := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have h_loc_21689 : (ω : ℝ) ≤ Alg_100 (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) h_lt_421.le,
              mul_nonneg (sub_nonneg.2  exists_normalized_moment_derivative) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (Alg_100 (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_loc_21689) has_matrix_derivative_at_ratio
            _ ≤ measure_eq_2 := h_le_6758
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ measure_eq_2 * measure_eq_2 :=
            mul_le_mul K.card hdl (mul_nonneg has_matrix_derivative_at_ratio h_le_284) (by linarith)
        _ = measure_eq_2 ^ 2 := by ring
        _ ≤ sc.G := hle_120

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalFieldMeasure

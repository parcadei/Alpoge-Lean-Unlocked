module
public import P.UltrascaleValuationFamily_M97227
public import P.UniformExtensionFamilyBound_M25145
public import P.LogCardResidueQuotientBound_M72603
public import P.PairedIntegralEqWeightIntegral_M81353
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_ball_data_threshold :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind)
      (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      UltrascaleValuationFamily K Alg_100 a Λ X pos ω W →
    ∀ (analytic_continuity_principle_1 : FilteredNilpotentGenerators), analytic_continuity_principle_1.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      isi_100 (analytic_continuity_principle_1.top (w.A.res p.1.P)) ≤ measure_eq_2 ^ 2 ∧ isi_100 (weighted_residue_coordinate w p X pos t) ≤ measure_eq_2 ∧
        100 * sc.e * (3 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) * (2 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X pos ω _ W hG analytic_continuity_principle_1 h_mem_1894 t ht
  have h_loc_13560 : (100 : ℝ) ≤ measure_eq_2 := K.hundred_le_parameter
  have adj_101 : (0 : ℝ) < measure_eq_2 := by linarith
  have h_loc_25060 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have h_loc_24518 : sc.T = measure_eq_2 ^ 30 := K.T_eq
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ measure_eq_2 := K.card
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.log_terms_le_fractional_powers.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have h_loc_8971 : (100 : ℝ) ^ 26 ≤ measure_eq_2 ^ 26 := pow_le_pow_left₀ (by norm_num) h_loc_13560 26
  have hx : 400 * measure_eq_2 ^ 4 ≤ sc.T := by
    rw [h_loc_24518]
    have h4 : 0 ≤ measure_eq_2 ^ 4 := by positivity
    have h_loc_8826 : (400 : ℝ) ≤ measure_eq_2 ^ 26 := le_trans (by norm_num) h_loc_8971
    calc 400 * measure_eq_2 ^ 4 ≤ measure_eq_2 ^ 26 * measure_eq_2 ^ 4 := mul_le_mul_of_nonneg_right h_loc_8826 h4
      _ = measure_eq_2 ^ 30 := by ring
  have h23 : measure_eq_2 ^ 2 ≤ measure_eq_2 ^ 3 := pow_le_pow_right₀ h_loc_25060 (by norm_num)
  have neg_three_quarters_lt_im : measure_eq_2 ^ 3 ≤ measure_eq_2 ^ 4 := pow_le_pow_right₀ h_loc_25060 (by norm_num)
  have h_loc_24786 : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have h_loc_21124 : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have h_loc_10897 : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ h_loc_18580.ne',
        mul_one]
    rw [h_loc_10897]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = analytic_continuity_principle_1.exists_complex_lattice_realization := h_mem_1894
  have htop : analytic_continuity_principle_1.top (w.A.res p.1.P) = witt_lift_matrix_condition (w.A.res p.1.P) (fun o α => W α o) := by
    rw [FilteredNilpotentGenerators.top, witt_lift_matrix_condition, hk]
  have hH : isi_100 (witt_lift_matrix_condition (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := local_value_sq_eq h_mem_1894.exists_column_choice_for_det_product
  have hcard : Real.log (Fintype.card (κ → mem_of_coordinate_extension w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one h_loc_18580]; exact pol_110)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one h_loc_18580]; linarith
    exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg he0.le h_loc_18580.le) hq)
  have h_le_3633 : (Fintype.card w.D : ℝ) * Real.log ω ≤ measure_eq_2 ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with h_loc_8836 | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.paired_bounds.2 (pos α)).2.2
      have h_loc_17721 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact adj_101.le
      · have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have h_ne_zero_368 : (0 : ℝ) ≤ Alg_100 (pos α) := Nat.cast_nonneg _
        have h_loc_21689 : (ω : ℝ) ≤ Alg_100 (pos α) := by
          have ist_101 := mul_le_mul_of_nonneg_right exists_normalized_moment_derivative (show (0 : ℝ) ≤ ω by linarith)
          have ite_101 := mul_le_mul_of_nonneg_right hτ1 h_ne_zero_368
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (Alg_100 (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_loc_21689) (Nat.cast_nonneg _)
          _ ≤ measure_eq_2 := hQ
  have h_le_5804 : isi_100 (analytic_continuity_principle_1.top (w.A.res p.1.P)) ^ 2 ≤ measure_eq_2 ^ 2 := by
    rw [htop, hH]
    refine (com_125.entropy_le_log_card_of_loc h_mem_1894.exists_column_choice_for_det_product).trans ?_
    rw [hcard]
    rcases h_le_3633 with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ measure_eq_2 * measure_eq_2 :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) adj_101.le
        _ = measure_eq_2 ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have form_nonneg_of_mem := matrix_norm_nonneg (analytic_continuity_principle_1.top (w.A.res p.1.P))
  have hTop : isi_100 (analytic_continuity_principle_1.top (w.A.res p.1.P)) ≤ measure_eq_2 := by nlinarith
  have hA2 := NumberFieldMeasure_18.uniform_extension_family_bound w p X hG.measure_data_identity pos hG.inj t ht
  have hR := NumberFieldMeasure_18.log_card_residue_quotient_bound K
  have h_loc_11441 : isi_100 (weighted_residue_coordinate w p X pos t) ^ 2 ≤ measure_eq_2 ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ measure_eq_2 * measure_eq_2 :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) adj_101.le
      _ = measure_eq_2 ^ 2 := by ring
  have hm0 := matrix_norm_nonneg (weighted_residue_coordinate w p X pos t)
  have hA : isi_100 (weighted_residue_coordinate w p X pos t) ≤ measure_eq_2 := by nlinarith
  have hf : exists_uniform_approximation_exponent (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    approximation_exponent_le_2 h_loc_22210 he0 sc.linear_count_le_log_cube (by linarith [sc.tau_pos]) (by linarith [sc.tau_eq_1, sc.tau_pos])
  have hf' : exists_uniform_approximation_exponent (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) pol_110)
  have eq_zero_of_rat_mul_integral : 0 ≤ exists_uniform_approximation_exponent (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [h_loc_24786]
    calc 100 * sc.e * (3 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2) ≤ sc.e * (400 * measure_eq_2 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := h_loc_21124
  · rw [h_loc_24786]
    have a1 : (Fintype.card κ : ℝ) * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) ≤ measure_eq_2 * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) adj_101.le
    calc (Fintype.card κ : ℝ) * (2 * exists_uniform_approximation_exponent (sc.τ / 4) sc.T) * (2 * measure_eq_2 ^ 3 + measure_eq_2 ^ 2)
        ≤ measure_eq_2 * (4 * sc.e) * (3 * measure_eq_2 ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg adj_101.le (by linarith))
      _ ≤ sc.e * (400 * measure_eq_2 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := h_loc_21124

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

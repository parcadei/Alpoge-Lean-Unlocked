module
public import P.WeightedIncidenceOperator_M91876
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M48227
public import P.SumModelLevelIntegralLe_M89170
public import P.StepEqConstTopOfLeNegBound_M93951
public import P.ModelLevelIntegralConstTop_M92907
public import P.ValuationExponentNonneg_M07124
public import P.IntegrableModelLevelStep_M24548
public import P.IntegrableCompStep_M80470

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem sum_model_level_integrals {ι : O →+* prime_field_alg_closure P} {RationalSymplecticTransport : Fin_101.{0} (prime_field_alg_closure P)} (Z : GradedCoefficientSystem B ι RationalSymplecticTransport) {k : ℕ}
    (D : Data_1 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.arithmetic_compatibility_of_three_comparisons : ℝ)) D.arithmetic_compatibility_of_three_comparisons).indicator 1 a +
        2 * R * Z.valuation_pow_degree_le_of_total_degree_le (D.exi_107.step a) ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.arithmetic_compatibility_of_three_comparisons : ℝ)) D.arithmetic_compatibility_of_three_comparisons
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.sum_model_level_integral_le Z (D.exi_107.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := model_statistic_le_one B.pairing_singleton_eq_integral (D.exi_107.step a)
    have rat_norm_inv_two_le_one : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have h_loc_11950 := Z.valuation_exponent_nonneg (D.exi_107.deg a) ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q
    have hsum : ∑ i : Fin q, B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.arithmetic_compatibility_of_three_comparisons : ℝ)) with h1 | h1
      · rw [step_eq_const_top_of_le_neg_bound D h1]
        exact Finset.sum_eq_zero fun i _ => B.model_level_integral_const_top _ _
      · have h2 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [step_eq_bot_of_gt D h2]
        exact Finset.sum_eq_zero fun i _ => B.model_level_integral_const_bot _ _
    rw [hsum]
    positivity

theorem integral_model_level_shift {ι : O →+* prime_field_alg_closure P} {RationalSymplecticTransport : Fin_101.{0} (prime_field_alg_closure P)} (Z : GradedCoefficientSystem B ι RationalSymplecticTransport) {k : ℕ}
    (D : Data_1 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * R * Z.valuation_neighborhood_condition D.exi_107 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q) / q := by
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.integrable_model_level_step D.exi_107 _ _
  have h_linIndep_14 : Integrable ((Set.Ioc (-(D.arithmetic_compatibility_of_three_comparisons : ℝ)) D.arithmetic_compatibility_of_three_comparisons).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.arithmetic_compatibility_of_three_comparisons : ℝ)) D.arithmetic_compatibility_of_three_comparisons).indicator 1 a :=
    h_linIndep_14.const_mul _
  have h_loc_11950 : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.valuation_pow_degree_le_of_total_degree_le (D.exi_107.step a) ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q :=
    (Z.integrable_step_valuation D.exi_107 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * R * Z.valuation_neighborhood_condition D.exi_107 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.arithmetic_compatibility_of_three_comparisons : ℝ)) D.arithmetic_compatibility_of_three_comparisons).indicator 1 a +
            2 * R * Z.valuation_pow_degree_le_of_total_degree_le (D.exi_107.step a) ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add h_loc_11950)
            fun a => B.sum_model_level_integrals Z D u hq R a
      _ = 4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * R * Z.valuation_neighborhood_condition D.exi_107 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q := by
          rw [integral_add hind h_loc_11950, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _; linarith),
            GradedCoefficientSystem.valuation_neighborhood_condition]
          ring
  have eva_108 : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le eva_108 (f := fun i : Fin q =>
      ∫ a, B.model_level_integral (D.exi_107.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * R * Z.valuation_neighborhood_condition D.exi_107 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ tan_101.ne']
      exact hsum)
  exact ⟨i, hi⟩

end PrimeIdealModel
end com_125.Field

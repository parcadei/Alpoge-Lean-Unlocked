module
public import P.GaloisNumberFieldCondition_M71675
public import P.PeriodUniformization_M74610
public import P.FinitePolynomialSystemEstimate_M46412
public import P.ExponentialRadiusMono_M74540

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

theorem galois_condition_of_prime_tests (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : galois_field_bound L) :
    galois_number_field_condition_4 L := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR p hp σ₀ σ₁ _ _ _ _ j hcard τ S hφ hf l Lw combine_arithmetic_bounds hout hL h_mem_592 N _ h_arg_11094 h_arg_10458 _ _ _ _ X T₀ T₁ h_mem_2028 h_loc_22292
    h_loc_369 Alg_100 _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' h_le_3400 h_arg_4719 V₀ V₀' h_ne_zero_1096 h_arg_4087 hq hq' x x' hx hx'
  have hβ := g.beta_condition
  have hη := g.inv_sq_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have polynomial_relation_iff : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have h_linIndep_45 : ∀ i, (S (some (.inr j), τ)).f i ≤ (S (none, τ)).f i ∧
      (S (none, τ)).f i ≤ (S (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [combine_arithmetic_bounds i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_loc_12016 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    com_125.exponential_radius_mono g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := com_125.exponential_radius_mono g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have spe_100 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_loc_12721 : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have h_exists_36 : ∀ m μ, (S (some (.inr j), τ)).concatenate_intervals m μ ≤ (S (none, τ)).concatenate_intervals m μ ∧
      (S (none, τ)).concatenate_intervals (m + 1) μ ≤ (S (some (.inr j), τ)).concatenate_intervals m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      have key : ∀ (s : ValuativeRankOneBounds g) (m : ℕ), s.concatenate_intervals m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => com_125.concatenate_intervals_apply_1 s hi h_loc_12518 m
      simp only [key, hφ]
      exact ⟨com_125.indicator_lt_mono (h_linIndep_45 i).1, com_125.indicator_succ_lt_le (h_linIndep_45 i).2⟩
    · push_neg at hμ
      simp only [com_125.concatenate_eq_zero_of_not_mem _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S (none, τ)).concatenate_intervals m μ : ℝ) - (S (some (.inr j), τ)).concatenate_intervals m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S (none, τ)).concatenate_intervals m μ : ℝ) - (S (some (.inr j), τ)).concatenate_intervals m μ) ∧
        g.β * (((S (none, τ)).concatenate_intervals m μ : ℝ) - (S (some (.inr j), τ)).concatenate_intervals m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i, hi, h_loc_12518⟩ := hμ
      have key : ∀ (s : ValuativeRankOneBounds g) (m : ℕ), s.concatenate_intervals m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => com_125.concatenate_intervals_apply_1 s hi h_loc_12518 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := combine_arithmetic_bounds i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j), τ)).f i := by
          by_contra eva_108
          rcases Nat.lt_or_gt_of_ne eva_108 with h1 | h1
          · simp [h1, show m < (S (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (S (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((S (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_loc_12518.1
        have h_le_8774 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_loc_12518.2
        have e1 := com_125.exponential_radius_mono g (show min l g.K ≤ i by omega)
        have e2 := com_125.exponential_radius_mono g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have spe_100 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le polynomial_relation_iff, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [com_125.concatenate_eq_zero_of_not_mem _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (S (none, τ')).concatenate_intervals = (S (some (.inr j), τ')).concatenate_intervals := by
    intro τ' hτ'
    funext m μ
    unfold ValuativeRankOneBounds.concatenate_intervals
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, h_mem_592 τ' hτ' i]
  let integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 :=
    { j := j, τ := τ, card := hcard, a := fun α => (S α).concatenate_intervals,
      concatenate_intervals := fun α => com_125.concatenate_intervals_bound (S α) (hf α), scaled_pair_bound := fun α => com_125.concatenate_intervals_is_ball_bound (S α),
      le_one := fun α => com_125.concatenate_intervals_le_one_1 (S α), fin_100 := g.β, beta_le_mul := le_rfl,
      le_scaled_bound := le_mul_of_one_le_right hβ.le polynomial_relation_iff, int := h_exists_36, field_tower_derivation_property_of_uniformity := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, mem_family := h_mem_2028, local_condition_1 := h_loc_22292, eventually_norm_sub_fderiv_le_second_variable := h_loc_369, U := U, uniform_comparison := hU,
      initial_bound_eq := hU₀, random_variable_refl := hU₁, uniform_power_bounds := hQb, local_galois_condition := hE, index_bounds := ⟨hN, hN'⟩ }
  exact hc w sc g hR σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100 integer_index_set p hp _ _ hlo h_loc_12016 hhi h_loc_12721 (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' h_le_3400 h_arg_4719 V₀ V₀' h_ne_zero_1096 h_arg_4087 hq hq' x x' hx hx'

theorem galois_condition_of_measure (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L) : galois_number_field_condition_4 L :=
  galois_condition_of_prime_tests L (finite_polynomial_system_estimate hH)

end com_125.Field.Quantitative_1

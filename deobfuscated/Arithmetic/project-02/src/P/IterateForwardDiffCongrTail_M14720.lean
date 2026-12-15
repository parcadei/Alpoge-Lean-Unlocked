import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem iterate_forward_diff_congr_tail (n : ℕ) :
    ∀ (f g : ℕ → ℤ) (m₀ : ℕ), (∀ k, m₀ ≤ k → f k = g k) →
      ∀ k, m₀ ≤ k → (fwdDiff 1)^[n] f k = (fwdDiff 1)^[n] g k := by
  induction n with
  | zero => intro f g m₀ h k hk; exact h k hk
  | succ n ih =>
    intro f g m₀ h k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih _ _ m₀ (fun j hj => ?_) k hk
    simp only [fwdDiff]
    rw [h j hj, h (j + 1) (by omega)]

theorem differential_continuity_condition_28 : continuous_differentiability_condition_2 := by
  intro l sc n
  induction n with
  | zero =>
    intro X _ U B _ _
    simp only [exists_finite_coordinates_of_rel_prime, Filter.eventually_pure]
    intro m _
    rw [(l.line 0).2.2.2.1 X U]
    rfl
  | succ n ih =>
    intro X _ U B hU hB
    have exists_bounded_automorphy_factor_1 : ∀ᵐ a : Space_1 (n + 1 + 1), (U.slice a).Δ ≠ 0 := (l.slice _ X U hU).1
    have aev_102 : ∀ᵐ a : Space_1 (n + 1 + 1), ∀ m : ℕ, 1 ≤ m →
        dim (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
          dim (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α)) +
            dim ((U.slice a).exists_spanning_families_of_power_bound (B + (m : ℝ) • (U.slice a).α)) := by
      rw [ae_all_iff]
      intro m
      by_cases hm : 1 ≤ m
      · filter_upwards [sc (n + 1) X U B m hU hB hm] with a ha _ using ha
      · exact Filter.Eventually.of_forall fun a h => absurd h hm
    rw [exists_finite_coordinates_of_rel_prime, Filter.eventually_bind]
    filter_upwards [exists_bounded_automorphy_factor_1, aev_102] with a ha hc
    obtain ⟨commuting_matrix_polynomial_relation, -, -, -, hme_109, -, -⟩ := (l.slice _ X U hU).2 a ha
    rw [Filter.eventually_map]
    filter_upwards [ih X (U.slice a) B commuting_matrix_polynomial_relation (hme_109 B hB)] with L hL
    intro m hm
    rw [← (l.line n).2.2.2.2.1 X U a L, ← hL m hm, Function.iterate_succ_apply]
    refine iterate_forward_diff_congr_tail n _ _ 1 (fun k hk => ?_) m hm
    simp only [fwdDiff]
    rw [hc k hk]
    push_cast
    ring

end w_arith.PolynomialLinearAlgebra_1.Count_1

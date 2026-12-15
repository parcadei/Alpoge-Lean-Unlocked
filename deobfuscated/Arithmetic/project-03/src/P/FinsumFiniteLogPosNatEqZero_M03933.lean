module
public import P.FiniteSupportFinitePlaceOrder_M46181

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField Real Module

private theorem finite_place_nat_cast_le_one_4 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := fun x : F => w x) (by simp) (by simp)
    (fun x y => w.add_le x y)

private theorem finsum_finite_log_pos_nat_eq_zero {F : Type} [Field F] [NumberField F] (n : ℕ) :
    ∑ᶠ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun w => (posLog_eq_zero_iff _).mpr ?_
  rw [abs_of_nonneg (apply_nonneg w _)]
  exact finite_place_nat_cast_le_one_4 w n

private theorem sum_infinite_log_pos_nat_eq {F : Type} [Field F] [NumberField F] {n : ℕ}
    (hn : 0 < n) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w (n : F)) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast hn
  simp_rw [InfinitePlace.map_natCast, posLog_eq_log h1, ← Finset.sum_mul]
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]

theorem number_field_height_formula : prime_ideal_distribution_condition := by
  intro F _ _ n hn
  rw [NumberField.logHeight₁_eq, sum_infinite_log_pos_nat_eq hn,
    finsum_finite_log_pos_nat_eq_zero, add_zero]

end w_arith.IntegralWeierstrassModels_2

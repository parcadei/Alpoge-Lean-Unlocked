module
public import P.IteratedComputableBound_M93280
public import P.IntegerInequalityOfNatural_M75014

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

theorem computable_bound_of_consecutive_count {K : ℕ → ℕ} (hK : growth_bound_condition K) (h₁ : square_mul_cube_representation)
    (h₂ : natural_growth_condition) (h₃ : natural_bound_1) (h : consecutive_count_explicit_bound) :
    computable_growth_condition (iterated_computable_bound K) := by
  intro j x hx
  have hK' : NaturalInequalityAt_1 (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem computable_bound_of_effective_power {K : ℕ → ℕ} (hK : growth_bound_condition K)
    (h : effective_power_bound) : computation_bound_condition (computation_bound_1 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (integer_inequality_of_natural_1 (by norm_num) h')

end w_arith.FiniteIndexFilters.ExplicitInequalities_1

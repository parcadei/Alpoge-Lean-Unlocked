import P.IndependenceBoundsOfModelLiftingJump_M79287

section

namespace ExplicitBounds_1.CountingFieldsBounds_1
open CountingFields_1 ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds

def AllCountsWith_1 (C : ℕ → ℕ) : Prop :=
    UnramifiedOutsideWith_1 C ∧ DiscriminantMultiplicityWith_1 C ∧ NearlyLinearWith_1 C ∧
  MalleUpperWith_1 C ∧ ClassGroupTorsionWith_1 C

theorem product_rpow_bound {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end ExplicitBounds_1.CountingFieldsBounds_1

end

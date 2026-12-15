module
public import P.TruncatedSeriesSeminorm_M63913
public import P.SpecialLinearCountLowerBound_M84279

@[expose] public section

namespace Corollaries_1

theorem matrix_count_eq_arithmetic_count (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    matrix_count p g T = ModularMatrixArithmetic.count_1 p g T :=
  rfl

theorem prime_matrix_identity : arithmetic_orbit_condition := by
  intro p _ g T hT hT₀
  rw [matrix_count_eq_arithmetic_count]
  exact ModularMatrixArithmetic.special_linear_count_lower_bound g hT hT₀

end Corollaries_1

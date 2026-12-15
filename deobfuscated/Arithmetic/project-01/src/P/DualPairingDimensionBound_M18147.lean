import P.EquivariantCoordinateAlgebra_M95339

namespace ComplexArithmetic.K

open Complex ComplexConjugate
open int_106
variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
namespace phase_coefficient_condition

theorem dual_pairing_dimension_bound (ι : Alg_100 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ Alg_100))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end phase_coefficient_condition

open phase_coefficient_condition
end ComplexArithmetic.K

import P.EquivariantCoordinateAlgebra_M95339

namespace ComplexArithmetic.K

open Complex ComplexConjugate
open int_106

theorem exists_preimage_of_algebraic_2 (e : Alg_100 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra Alg_100 ℂ := e.toAlgebra
  have : IsScalarTower ℚ Alg_100 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral Alg_100 x := (h.tower_top Alg_100).isIntegral
  exact minpoly.mem_range_of_degree_eq_one Alg_100 x
    (IsAlgClosed.degree_eq_one_of_irreducible Alg_100 (minpoly.irreducible h1))

end ComplexArithmetic.K

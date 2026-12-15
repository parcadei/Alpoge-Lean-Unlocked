import P.FixedPairDecomposition_M00017

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {R : Type} [CommRing R]

theorem algebra_map_eq_single_zero_3 (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem laurent_series_smul_eq_mul (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul]

theorem smul_mem_subalgebra (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [laurent_series_smul_eq_mul]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem series_equiv_map_smul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [laurent_series_smul_eq_mul, laurent_series_smul_eq_mul, map_mul, AlgEquiv.commutes]

end w_arith.PolynomialLinearAlgebra_1.Genus_1

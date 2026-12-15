module
public import P.AevalAevalMapAlgebraMap_M21692

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial
open scoped Polynomial.Bivariate

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

theorem is_unit_of_residue_ne_zero_1 {a : R.base_valuation_subring} (ha : R.integer_to_subring a ≠ 0) : IsUnit a := by
  have hle : R.induced_real_valuation (algebraMap k L a) ≤ 1 := mem_iff_valuation_le_one.1 a.2
  have hlt : ¬ R.induced_real_valuation (algebraMap k L a) < 1 := by
    rw [← constant_eq_zero_iff_valuation_lt_one a.2, constant_growth_eq_integer_map]
    exact ha
  have h1 : R.induced_real_valuation (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.base_valuation_subring := by
    rw [ValuationSubring.mem_comap, mem_iff_valuation_le_one, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem exists_weighted_polynomial_relation {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.base_valuation_subring[X][Y], P'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine exists_lift_of_integral_coeffs fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem coeff_map_residue_bivariate {P : F[X][Y]} {P' : R.base_valuation_subring[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.integer_to_subring)).coeff j).coeff i = R.constant_growth_data (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (constant_growth_eq_integer_map _).symm

theorem algebra_map_aeval_aeval_1 {P : F[X][Y]} {P' : R.base_valuation_subring[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.base_valuation_subring k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [algebra_map_aeval_aeval, ← aeval_aeval_map_algebra_map (B := k), ← h, aeval_aeval_map_algebra_map]

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1

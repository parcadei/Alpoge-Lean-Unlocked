import P.DualTangentDecomposition_M69582

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem subfield_differential_condition : integral_ideal_condition_of_interpolation := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : wit_100 g C.card_mul_error_le => exists_polynomial_linear_expansion hL hC hk hφ hm (C.ring.mul_mem hφ (family_mem_ring C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using matrix_polynomial_relation (φ := φ) (v := fun j : wit_100 g C.card_mul_error_le => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [algebra_map_mul_eq_smul, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := exists_polynomial_linear_expansion hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← algebra_map_mul_eq_smul, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (card_residue_class_lt_multiple hC), complex_matrix_relation_1 hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (map_cell_measure ρ) (hN j)
    simp only [map_mul, map_add, map_sum, map_cell_measure_smul, map_bivariate_aeval] at e
    rw [hφ']
    exact e

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts

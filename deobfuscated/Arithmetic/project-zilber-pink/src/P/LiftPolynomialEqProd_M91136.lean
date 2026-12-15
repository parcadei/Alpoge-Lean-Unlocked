module
public import P.PolynomialTupleMemCongr_M91974
public import P.LiftPolynomialEqProd_M34514

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.ArithmeticMeasures.GaloisPolynomials
open Ari_102 Polynomial
open com_125.PolynomialLinearAlgebra (indexed_sum_kernel coordinate_degree exponent_sum_erase nat_degree_indexed_sum_kernel_le reflect_indexed_sum_kernel coeff_zero_pair_mul linear_mul_coeff_succ nat_degree_linear_pow_le nat_degree_prod_linear_pow_le reflect_polynomial_of_pair reflect_pair_pow swap_prod_polynomial_of_pair is_coprime_polynomial_of_pair_of_mul_ne_mul polynomial_of_pair_not_dvd_const coprime_kernel_relation)

section colored_interpolation_condition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ)
  (e : ℕ)

def rational_coordinate_pair (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def block_index_matrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (lift_polynomial_2 E s * X ^ (j : ℕ)).coeff r)
    (fun p => (indexed_sum_kernel s e (rational_coordinate_pair E) p).coeff r) c

theorem lift_polynomial_eq_prod : lift_polynomial_2 E s = ∏ v, polynomial_of_pair (rational_coordinate_pair E v 0) ^ s v := rfl

theorem block_index_matrix_inl (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    block_index_matrix E s e r (Sum.inl j) = weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v) r j := rfl

theorem block_index_matrix_inr (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    block_index_matrix E s e r (Sum.inr p) = (indexed_sum_kernel s e (rational_coordinate_pair E) p).coeff r := rfl

theorem indexed_kernel_sum_expansion (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    arithmeticAction_1 h.W.M.W (block_index_matrix E s e) x =
      arithmeticAction_1 h.W.M.W (weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, polynomial_vector_tuple (e + ∑ v, s v) (indexed_sum_kernel s e (rational_coordinate_pair E) p) (x (Sum.inr p)) := by
  funext r
  simp only [binary_map_apply_eq_sum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, polynomial_vector_tuple, block_index_matrix_inl, block_index_matrix_inr]

end colored_interpolation_condition

end com_125.Field.ArithmeticMeasures.GaloisPolynomials

module
public import P.LiftPolynomialEqProd_M91136

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.ArithmeticMeasures.GaloisPolynomials
open Ari_102 Polynomial
open com_125.PolynomialLinearAlgebra (indexed_sum_kernel coordinate_degree exponent_sum_erase nat_degree_indexed_sum_kernel_le reflect_indexed_sum_kernel coeff_zero_pair_mul linear_mul_coeff_succ nat_degree_linear_pow_le nat_degree_prod_linear_pow_le reflect_polynomial_of_pair reflect_pair_pow swap_prod_polynomial_of_pair is_coprime_polynomial_of_pair_of_mul_ne_mul polynomial_of_pair_not_dvd_const coprime_kernel_relation)

section point_set_degree_condition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) {s : Fin k → ℕ} {e : ℕ}

def polynomial_of_block_coefficients (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  lift_polynomial_2 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * indexed_sum_kernel s e (rational_coordinate_pair E) p

theorem block_matrix_mul_vec_eq_coeff (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (block_index_matrix E s e).mulVec c r = (polynomial_of_block_coefficients E c).coeff r := by
  have h1 : ∀ j : Fin e, lift_polynomial_2 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (lift_polynomial_2 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, block_index_matrix_inl, block_index_matrix_inr, weighted_atlas_transform.rectangular_polynomial_matrix,
    polynomial_of_block_coefficients, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem nat_degree_block_polynomial_le (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (polynomial_of_block_coefficients E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold polynomial_of_block_coefficients
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := nat_degree_prod_linear_pow_le Finset.univ (fun v => rational_coordinate_pair E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [lift_polynomial_eq_prod]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (nat_degree_indexed_sum_kernel_le he _ p)

theorem reflect_finset_sum {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflect_block_polynomial (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    reflect (e + ∑ v, s v - 1) (polynomial_of_block_coefficients E c) =
      (∏ v, polynomial_of_pair ((rational_coordinate_pair E v 0).2, (rational_coordinate_pair E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * indexed_sum_kernel s e (fun v a => ((rational_coordinate_pair E v a).2, (rational_coordinate_pair E v a).1)) p := by
  unfold polynomial_of_block_coefficients
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, lift_polynomial_eq_prod,
      reflect_mul _ _ (nat_degree_prod_linear_pow_le _ _ _) h2, swap_prod_polynomial_of_pair]
  · rw [reflect_finset_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, reflect_indexed_sum_kernel he]

theorem coordinate_at_infinity_ne_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] using this

theorem coefficients_zero_of_block_polynomial_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
    (hc : polynomial_of_block_coefficients E c = 0) : c = 0 := by
  have hrel := reflect_block_polynomial E he c
  rw [hc, reflect_zero] at hrel
  have hd := coprime_kernel_relation (fun v => ((rational_coordinate_pair E v 0).2, (rational_coordinate_pair E v 0).1))
    (fun v => ((rational_coordinate_pair E v 1).2, (rational_coordinate_pair E v 1).1)) s (coordinate_degree s e) (fun v => coordinate_at_infinity_ne_zero E h₀ v)
    (fun v => is_coprime_polynomial_of_pair_of_mul_ne_mul fun h => E.det v (by
      simp only [rational_coordinate_pair] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => is_coprime_polynomial_of_pair_of_mul_ne_mul fun h => E.exists_uniform_weight_relation hvu (by
      simp only [rational_coordinate_pair] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : lift_polynomial_2 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [polynomial_of_block_coefficients, hr] using hc
  have hπ : lift_polynomial_2 E s ≠ 0 := by
    rw [lift_polynomial_eq_prod]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => coordinate_at_infinity_ne_zero E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [polynomial_of_pair, rational_coordinate_pair] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem block_matrix_kernel_eq_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (block_index_matrix E s e).mulVec c = 0) : c = 0 := by
  apply coefficients_zero_of_block_polynomial_zero E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [block_matrix_mul_vec_eq_coeff] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := nat_degree_block_polynomial_le E he c; omega)

theorem eq_zero_of_block_matrix_action_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : arithmeticAction_1 h.W.M.W (block_index_matrix E s e) x = 0) : x = 0 := by
  have exists_det_difference_representation : LinearMap.ker (Matrix.toLin' (block_index_matrix E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => block_matrix_kernel_eq_zero E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (block_index_matrix E s e)).exists_leftInverse_of_injective exists_det_difference_representation
  have hst : LinearMap.toMatrix' g * block_index_matrix E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (block_index_matrix E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = arithmeticAction_1 h.W.M.W (LinearMap.toMatrix' g * block_index_matrix E s e) x := by rw [hst]; simp
    _ = arithmeticAction_1 h.W.M.W (LinearMap.toMatrix' g) (arithmeticAction_1 h.W.M.W (block_index_matrix E s e) x) := matrix_mul_action_eq_comp_apply _ _ _
    _ = 0 := by rw [hx, map_zero]



end point_set_degree_condition

end com_125.Field.ArithmeticMeasures.GaloisPolynomials

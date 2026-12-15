module

public import P.PolynomialExpressionBoundMapOfMonomial_M13422
public import P.CoordinateWeightMap_M48699
public import P.IsTranscendenceBasisSumElim_M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K} {n : ℕ}

def exists_glued_residue_data (H : Matrix (Fin 3) (Fin 3) K) : polynomial_data_over_field K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem transform_linear_form_eq (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [exists_glued_residue_data, polynomial_expression_bound_map_of_monomials, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem nat_degree_glued_coeff_le (H : Matrix (Fin 3) (Fin 3) K) (F : polynomial_data_over_field K) (d : ℕ) :
    ((exists_glued_residue_data H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [exists_glued_residue_data, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, exists_glued_residue_data, MvPolynomial.aeval_X, ← exists_glued_residue_data, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev AnalyticCoordinateData (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def transformed_coefficient_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → polynomial_data_over_field K) : Matrix (AnalyticCoordinateData q) ι K := fun a j =>
  ((exists_glued_residue_data H (f j)).coeff a.1).coeff a.2
def induced_coordinate_matrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (AnalyticCoordinateData q) (Mat_100 n) K := transformed_coefficient_matrix H q fun m => compare_compatible_matrix_images K m.1

theorem homogeneous_matrix_mul {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → polynomial_data_over_field K}
    (hf : ∀ j, (f j).IsHomogeneous n) : induced_coordinate_matrix H q n * polynomial_data_coefficient_matrix f n = transformed_coefficient_matrix H q f := by
  ext a j
  exact sum_coeff_eq_functional (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (exists_glued_residue_data H).toLinearMap) (hf j)

def eventually_filtration_succ_eq (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (AnalyticCoordinateData q) :=
  PolynomialMatrixAction.assemble_subobjects (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : AnalyticCoordinateData q)) fun d => A (d + 1)

theorem mem_filtration_iff_mem_components {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (eventually_filtration_succ_eq q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := PolynomialMatrixAction.mem_coordinate_pullback_iff _

theorem coordinate_weight_eq_sum (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    prime_coordinate_weight_1 (eventually_filtration_succ_eq q A) = ∑ d ∈ Finset.range q, prime_coordinate_weight_1 (A (d + 1)) := by
  rw [eventually_filtration_succ_eq, weight_assemble_eq_sum Function.bijective_id, Finset.sum_range fun d => prime_coordinate_weight_1 (A (d + 1))]

theorem inf_filtration_eq_filtration_inf {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, eventually_filtration_succ_eq q (A v) = eventually_filtration_succ_eq q fun e => ⨅ v, A v e :=
  ext_apply_of_mem fun _ => by simp only [PolynomialMatrixAction.mem_iinf_iff, mem_filtration_iff_mem_components]; exact forall_comm

theorem exists_polynomial_degree_lt {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : polynomial_data_over_field K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials l ^ j * F)).coeff d = matrix_row_polynomial g 0 ^ j * f := by
  have e : exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials l) = C (matrix_row_polynomial g 0) * C (C c) * X := by
    simp only [transform_linear_form_eq, hl, matrix_row_polynomial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (nat_degree_glued_coeff_le H F (d - j))
    exact NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem map_adjoint_subspace_le {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (rational_adjoint_subspace g z R n).map (induced_coordinate_matrix H q n) ≤ eventually_filtration_succ_eq q (NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g' fun j => z.step (R - j)) := by
  rw [rational_adjoint_subspace, int_102.Sub.ring_map_comp_compatible, transformed_monomial_span_eq, homogeneous_matrix_mul H q (transformed_monomial_homogeneous g)]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_filtration_iff_mem_components.2 fun d => ?_
  have e : (fun i => arithmeticAction_1 M.W (transformed_coefficient_matrix H q fun m : Mat_100 n => transformed_monomial g m.1) x ⟨d, i⟩) =
      ∑ m : Mat_100 n, NumberFieldGenerationBounds.exi_110 (d + 1) ((exists_glued_residue_data H (transformed_monomial g m.1)).coeff d) (x m) := by
    funext i
    rw [binary_map_apply_eq_sum, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := exists_polynomial_degree_lt hl (m.1 0) (polynomial_expression_bound_map_of_monomials (g 1) ^ m.1 1 * polynomial_expression_bound_map_of_monomials (g 2) ^ m.1 2) d
  rw [transformed_monomial, Fin.prod_univ_three, mul_assoc, e]
  refine NumberFieldGenerationBounds.row_polynomial_reduction_mem hg' _ (fun r hr => z.anti ?_ ((mem_coordinate_product_iff _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis

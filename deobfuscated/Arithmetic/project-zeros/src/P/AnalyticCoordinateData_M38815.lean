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
  simp only [exists_glued_residue_data, polynomial_expression_bound_map_of_monomials, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem nat_degree_coeff_mul_le {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem nat_degree_glued_coeff_le (H : Matrix (Fin 3) (Fin 3) K) (F : polynomial_data_over_field K) (d : ℕ) :
    ((exists_glued_residue_data H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [exists_glued_residue_data, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine nat_degree_coeff_mul_le hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [exists_glued_residue_data]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev AnalyticCoordinateData (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def transformed_coefficient_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → polynomial_data_over_field K) : Matrix (AnalyticCoordinateData q) ι K := fun a j =>
  ((exists_glued_residue_data H (f j)).coeff a.1).coeff a.2
def induced_coordinate_matrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (AnalyticCoordinateData q) (Mat_100 n) K := transformed_coefficient_matrix H q fun m => compare_compatible_matrix_images K m.1

theorem homogeneous_matrix_mul {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → polynomial_data_over_field K}
    (hf : ∀ j, (f j).IsHomogeneous n) : induced_coordinate_matrix H q n * polynomial_data_coefficient_matrix f n = transformed_coefficient_matrix H q f := by
  ext a j
  conv_rhs => rw [transformed_coefficient_matrix, polynomial_coefficient_expansion (hf j)]
  simp only [Matrix.mul_apply, induced_coordinate_matrix, transformed_coefficient_matrix, polynomial_data_coefficient_matrix, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def eventually_filtration_succ_eq (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (AnalyticCoordinateData q) :=
  PolynomialMatrixAction.assemble_subobjects (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : AnalyticCoordinateData q)) fun d => A (d + 1)

theorem mem_filtration_iff_mem_components {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (eventually_filtration_succ_eq q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  PolynomialMatrixAction.mem_coordinate_pullback_iff _

theorem coordinate_weight_eq_sum (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    prime_coordinate_weight_1 (eventually_filtration_succ_eq q A) = ∑ d ∈ Finset.range q, prime_coordinate_weight_1 (A (d + 1)) := by
  rw [eventually_filtration_succ_eq, weight_assemble_eq_sum (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : AnalyticCoordinateData q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => prime_coordinate_weight_1 (A (d + 1))) q

theorem inf_filtration_eq_filtration_inf {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, eventually_filtration_succ_eq q (A v) = eventually_filtration_succ_eq q fun e => ⨅ v, A v e := by
  simp only [eventually_filtration_succ_eq, PolynomialMatrixAction.assemble_subobjects, Fin_101.comap_finite_infimum]; exact iInf_comm

theorem exists_polynomial_degree_lt {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : polynomial_data_over_field K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials l ^ j * F)).coeff d = matrix_row_polynomial g 0 ^ j * f := by
  have coefficient_linear_map_3 : exists_glued_residue_data H (polynomial_expression_bound_map_of_monomials l) = X * C (C c * matrix_row_polynomial g 0) := by
    rw [transform_linear_form_eq, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, coefficient_linear_map_3, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h_loc_2026
  · refine ⟨C (c ^ j) * (exists_glued_residue_data H F).coeff (d - j), NumberFieldGenerationBounds.degree_lt_of_nat_degree_lt_1 ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := nat_degree_glued_coeff_le H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem map_adjoint_subspace_le {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (rational_adjoint_subspace g z R n).map (induced_coordinate_matrix H q n) ≤ eventually_filtration_succ_eq q (NumberFieldGenerationBounds.exists_unimodular_of_eval_independent g' fun j => z.step (R - j)) := by
  rw [rational_adjoint_subspace, int_102.Sub.ring_map_comp_compatible, transformed_monomial_span_eq, homogeneous_matrix_mul H q fun m => transformed_monomial_homogeneous g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (mem_coordinate_product_iff _ x).1 hx
  have hsum : arithmeticAction_1 M.W (transformed_coefficient_matrix H q fun m : Mat_100 n => transformed_monomial g m.1) x =
      ∑ m, fun a => transformed_coefficient_matrix H q (fun m : Mat_100 n => transformed_monomial g m.1) a m • x m := by
    funext a; rw [binary_map_apply_eq_sum, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => mem_filtration_iff_mem_components.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := exists_polynomial_degree_lt hl (m.1 0) (polynomial_expression_bound_map_of_monomials (g 1) ^ m.1 1 * polynomial_expression_bound_map_of_monomials (g 2) ^ m.1 2) d
  have wed_100 : (fun i : Fin (d + 1) => transformed_coefficient_matrix H q (fun m : Mat_100 n => transformed_monomial g m.1) ⟨d, i⟩ m • x m) =
      NumberFieldGenerationBounds.exi_110 ((d : ℕ) + 1) (matrix_row_polynomial g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [transformed_coefficient_matrix, NumberFieldGenerationBounds.exi_110, transformed_monomial, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [wed_100]
  refine NumberFieldGenerationBounds.row_polynomial_reduction_mem hg' _ (fun r hr => int_102.Sub.le_iff_pointwise.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis

import P.PrimePolynomialReduction_M47801

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index augmented_exponent weighted_monomial_index weighted_polynomial_submodule)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem coeff_teichmuller_mul_augmented (k : ℕ) (τ : ι → ℝ) (x : augmented_variable_index ι Unit s → witt_vector_ring p)
    (c : PrimeLocalAnalysis.padic_matrix_set_transform p) (l : augmented_variable_index ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ augmented_exponent n k τ l) * x l).coeff j = c ^ (augmented_exponent n k τ l * p ^ j) * (x l).coeff j := by
  rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, ← pow_mul]

private theorem augmented_witt_evaluation_bound (k : ℕ) (τ : ι → ℝ) (x : augmented_variable_index ι Unit s → witt_vector_ring p) (c : PrimeLocalAnalysis.padic_matrix_set_transform p)
    (a : Mat_100 (fun _ : augmented_variable_index ι Unit s => n)) (r : PrimeLocalAnalysis.padic_matrix_set_transform p) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ augmented_exponent n k τ l) * x l) (monomial a r) =
      c ^ weighted_monomial_index p n k τ a * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : augmented_variable_index ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, coeff_teichmuller_mul_augmented, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (augmented_exponent n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ weighted_monomial_index p n k τ a := by
    simp only [w_arith.E.finsupp_integer_weight_compatibility.weighted_monomial_index, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem eval_teichmuller_smul_augmented : teichmuller_scaling_eval := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, weighted_monomial_index p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [augmented_witt_evaluation_bound, hsupp a ha]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

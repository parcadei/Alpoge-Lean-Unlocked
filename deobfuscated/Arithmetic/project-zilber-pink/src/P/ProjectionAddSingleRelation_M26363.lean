import P.PrimePolynomialReduction_M47801

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff adjoint_relation_of_comparison)

private theorem projection_add_single_relation {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : augmented_variable_index ι Unit s → witt_vector_ring p) (hx : (x aeval_sum_eq_zero_iff).coeff 0 = 1) (b : Mat_100 (fun _ : augmented_variable_index ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (adjoint_relation_of_comparison n hn) e).prod fun (i : RelationTerm (fun _ : augmented_variable_index ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : RelationTerm (fun _ : augmented_variable_index ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := adjoint_relation_of_comparison n hn) (b := e) (pow_zero ((x aeval_sum_eq_zero_iff).coeff 0))
    (h := fun (i : RelationTerm (fun _ : augmented_variable_index ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (adjoint_relation_of_comparison (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (adjoint_relation_of_comparison (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem eval_eq_of_constant_coeff_one : transform_preserves_witt_evaluation := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (adjoint_relation_of_comparison n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact projection_add_single_relation hn x hx a _

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

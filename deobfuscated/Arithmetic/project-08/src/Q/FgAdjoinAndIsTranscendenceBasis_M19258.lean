module
public import Q.LinearFactorPowDvdOfWeightGap_M32042

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace MultivariatePolynomial_2
namespace RationalPolynomialRelations
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def exists_aeval_compatible_specialization (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

theorem specialize_variable (v : σ) : exists_aeval_compatible_specialization (k := k) v (X v) = Polynomial.X := by simp [exists_aeval_compatible_specialization]

theorem eval_specialization_at_variable (v : σ) (f : MvPolynomial σ k) : (exists_aeval_compatible_specialization v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [exists_aeval_compatible_specialization, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [exists_aeval_compatible_specialization, aeval_X]
    split_ifs with h <;> simp [h]

theorem specialize_supported_eq_const {v : σ} {s : Set σ} (wed_100 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : exists_aeval_compatible_specialization v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => wed_100 (h ▸ hu)
    simp [exists_aeval_compatible_specialization, this]
  | algebraMap r => simp [exists_aeval_compatible_specialization, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def coefficients_in_subalgebra (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem coefficients_in_subalgebra.add (hP : coefficients_in_subalgebra S P) (hQ : coefficients_in_subalgebra S Q) : coefficients_in_subalgebra S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem coefficients_in_subalgebra.fg_adjoin_and_is_transcendence_basis (hP : coefficients_in_subalgebra S P) (hQ : coefficients_in_subalgebra S Q) : coefficients_in_subalgebra S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem coefficients_in_subalgebra.mul (hP : coefficients_in_subalgebra S P) (hQ : coefficients_in_subalgebra S Q) : coefficients_in_subalgebra S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem coefficients_in_subalgebra.C {a : MvPolynomial σ k} (ha : a ∈ S) : coefficients_in_subalgebra S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem coefficients_in_subalgebra.polynomial_size_x_pow (m : ℕ) : coefficients_in_subalgebra S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem coefficients_in_subalgebra.X : coefficients_in_subalgebra S Polynomial.X := by
  simpa using coefficients_in_subalgebra.polynomial_size_x_pow (S := S) 1

theorem coefficients_in_subalgebra.derivative_coeff_bound (hP : coefficients_in_subalgebra S P) : coefficients_in_subalgebra S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem coefficients_split_supported {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    coefficients_in_subalgebra (supported k (s \ {v})) (exists_aeval_compatible_specialization v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [exists_aeval_compatible_specialization, aeval_X, h, if_true]; exact coefficients_in_subalgebra.X
    · simp only [exists_aeval_compatible_specialization, aeval_X, h, if_false]
      exact coefficients_in_subalgebra.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact coefficients_in_subalgebra.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem specialize_eval_eq_self {v : σ} {s : Set σ} (wed_100 : v ∉ s) (hP : coefficients_in_subalgebra (supported k s) P) :
    exists_aeval_compatible_specialization v (P.eval (X v)) = P := by
  calc exists_aeval_compatible_specialization v (P.eval (X v))
      = exists_aeval_compatible_specialization v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, specialize_supported_eq_const wed_100 (hP _), specialize_variable]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem eq_zero_of_eval_zero_of_degree_lt {v : σ} {s : Set σ} (wed_100 : v ∉ s) (hP : coefficients_in_subalgebra (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← specialize_eval_eq_self wed_100 hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def bounded_polynomial_projection (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem projection_coeff (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (bounded_polynomial_projection δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [bounded_polynomial_projection, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem derivation_polynomial_eval_chain_rule (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (bounded_polynomial_projection δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, bounded_polynomial_projection]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end RationalPolynomialRelations
end MultivariatePolynomial_2

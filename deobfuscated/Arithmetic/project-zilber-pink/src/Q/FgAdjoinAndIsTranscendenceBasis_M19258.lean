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

private theorem degree_preserving_specialization (v u : σ) : exists_aeval_compatible_specialization (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [exists_aeval_compatible_specialization]

private theorem variable_specialization (v : σ) (a : k) : exists_aeval_compatible_specialization (k := k) v (C a) = Polynomial.C (C a) := by
  simp [exists_aeval_compatible_specialization, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem specialize_variable (v : σ) : exists_aeval_compatible_specialization (k := k) v (X v) = Polynomial.X := by
  simp [degree_preserving_specialization]
theorem eval_specialization_at_variable (v : σ) (f : MvPolynomial σ k) : (exists_aeval_compatible_specialization v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [variable_specialization, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, degree_preserving_specialization]
    split_ifs with h <;> simp [h]
theorem specialize_supported_eq_const {v : σ} {s : Set σ} (wed_100 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : exists_aeval_compatible_specialization v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, variable_specialization]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, degree_preserving_specialization, if_neg (fun h : (u : σ) = v => wed_100 (h ▸ u.2)),
      Polynomial.C_mul]
def coefficients_in_subalgebra (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem coefficients_in_subalgebra.add (hP : coefficients_in_subalgebra S P) (hQ : coefficients_in_subalgebra S Q) : coefficients_in_subalgebra S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem coefficients_in_subalgebra.fg_adjoin_and_is_transcendence_basis (hP : coefficients_in_subalgebra S P) (hQ : coefficients_in_subalgebra S Q) : coefficients_in_subalgebra S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem coefficients_in_subalgebra.mul (hP : coefficients_in_subalgebra S P) (hQ : coefficients_in_subalgebra S Q) : coefficients_in_subalgebra S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem coefficients_in_subalgebra.C {a : MvPolynomial σ k} (ha : a ∈ S) : coefficients_in_subalgebra S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem coefficients_in_subalgebra.polynomial_size_x_pow (m : ℕ) : coefficients_in_subalgebra S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem coefficients_in_subalgebra.X : coefficients_in_subalgebra S Polynomial.X := by
  simpa using coefficients_in_subalgebra.polynomial_size_x_pow (S := S) 1
theorem coefficients_in_subalgebra.derivative_coeff_bound (hP : coefficients_in_subalgebra S P) : coefficients_in_subalgebra S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem coefficients_split_supported {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    coefficients_in_subalgebra (supported k (s \ {v})) (exists_aeval_compatible_specialization v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, variable_specialization]
    exact coefficients_in_subalgebra.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, degree_preserving_specialization]
    refine hp.mul ?_
    split_ifs with h
    exacts [coefficients_in_subalgebra.X, coefficients_in_subalgebra.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem specialize_eval_eq_self {v : σ} {s : Set σ} (wed_100 : v ∉ s) (hP : coefficients_in_subalgebra (supported k s) P) :
    exists_aeval_compatible_specialization v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, specialize_variable, specialize_supported_eq_const wed_100 (hP r)]
theorem eq_zero_of_eval_zero_of_degree_lt {v : σ} {s : Set σ} (wed_100 : v ∉ s) (hP : coefficients_in_subalgebra (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← specialize_eval_eq_self wed_100 hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def bounded_polynomial_projection (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem projection_coeff (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (bounded_polynomial_projection δ P).coeff r = δ (P.coeff r) := by
  simp only [bounded_polynomial_projection, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem derivation_polynomial_eval_chain_rule (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (bounded_polynomial_projection δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have log_height_add_le_of_finrank_le : ∀ P Q : A[X], bounded_polynomial_projection δ (P + Q) = bounded_polynomial_projection δ P + bounded_polynomial_projection δ Q := fun P Q => by
    ext; simp [projection_coeff]
  have h_monic_17 : ∀ n (a : A), bounded_polynomial_projection δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [projection_coeff, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, log_height_add_le_of_finrank_le, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [h_monic_17, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end RationalPolynomialRelations
end MultivariatePolynomial_2

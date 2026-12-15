import P.CoefficientHeightMonomialLe_M03596
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2.PolynomialDegree_2
open MvPolynomial

section analytic_coordinate_bound
variable {τ : Type} [Fintype τ]

def eval_polynomial_direction (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem directional_eval_add_2 (P Q : MvPolynomial τ ℤ) :
    eval_polynomial_direction x v (P + Q) = eval_polynomial_direction x v P + eval_polynomial_direction x v Q := by
  simp [eval_polynomial_direction, add_mul, Finset.sum_add_distrib]

theorem eval_direction_sub (P Q : MvPolynomial τ ℤ) :
    eval_polynomial_direction x v (P - Q) = eval_polynomial_direction x v P - eval_polynomial_direction x v Q := by
  simp [eval_polynomial_direction, sub_mul, Finset.sum_sub_distrib]

theorem eval_direction_constant (z : ℤ) : eval_polynomial_direction x v (C z) = 0 := by simp [eval_polynomial_direction]

theorem eval_direction_variable [DecidableEq τ] (u : τ) : eval_polynomial_direction x v (X u) = v u := by
  simp [eval_polynomial_direction, pderiv_X, Pi.single_apply]

theorem directional_eval_mul_2 (P Q : MvPolynomial τ ℤ) :
    eval_polynomial_direction x v (P * Q) = aeval x P * eval_polynomial_direction x v Q + aeval x Q * eval_polynomial_direction x v P := by
  simp only [eval_polynomial_direction, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem directional_eval_const_mul (z : ℤ) (P : MvPolynomial τ ℤ) : eval_polynomial_direction x v (C z * P) =
    z * eval_polynomial_direction x v P := by
  rw [directional_eval_mul_2, eval_direction_constant]
  simp

theorem directional_deriv_pow (P : MvPolynomial τ ℤ) (n : ℕ) :
    eval_polynomial_direction x v (P ^ n) = n * aeval x P ^ (n - 1) * eval_polynomial_direction x v P := by
  simp only [eval_polynomial_direction, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem eval_polynomial_direction_sum {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    eval_polynomial_direction x v (∑ i ∈ t, f i) = ∑ i ∈ t, eval_polynomial_direction x v (f i) := by
  simp only [eval_polynomial_direction, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem directional_deriv_single_eq_pderiv [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    eval_polynomial_direction x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [eval_polynomial_direction]

omit [Fintype τ] in
theorem pderiv_aeval_eq_sum_1 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem aeval_substitution {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem directional_derivative_substitution {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    eval_polynomial_direction x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * eval_polynomial_direction x v
        (φ l) := by
  simp only [eval_polynomial_direction, pderiv_aeval_eq_sum_1, map_sum, map_mul, aeval_substitution, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end analytic_coordinate_bound

def exists_homogeneous_substitution {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aeval_homogeneous_substitution_1 {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (exists_homogeneous_substitution q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [exists_homogeneous_substitution, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have height_bound_prod : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [height_bound_prod, hc, map_mul, map_pow]
  ring

theorem scaled_partial_derivative_sum {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (exists_homogeneous_substitution q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (eval_polynomial_direction a t) (aeval_homogeneous_substitution_1 q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, eval_polynomial_direction a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, directional_eval_const_mul, eval_direction_variable]
  have complex_linear_part_basis : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [directional_derivative_substitution] at h
  simp only [e, complex_linear_part_basis] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, directional_eval_const_mul, aeval_X_left_apply] at h
  simpa [eval_polynomial_direction] using h

theorem coefficient_height_const {σ : Type} (z : ℤ) : ExplicitBounds_1.coefficient_height (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, ExplicitBounds_1.coefficient_height_monomial_le]

theorem coefficient_height_variable {σ : Type} (u : σ) : ExplicitBounds_1.coefficient_height (X u : MvPolynomial σ ℤ) = 1 :=
  (ExplicitBounds_1.coefficient_height_monomial_le (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem coefficient_height_const_mul_var {σ : Type} (z : ℤ) (u : σ) : ExplicitBounds_1.coefficient_height (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, ExplicitBounds_1.coefficient_height_monomial_le]

theorem total_degree_const_mul_var_le_one {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem coefficient_height_add_le_1 {σ : Type} (P Q : MvPolynomial σ ℤ) : ExplicitBounds_1.coefficient_height (P - Q) ≤
    ExplicitBounds_1.coefficient_height P + ExplicitBounds_1.coefficient_height Q := by
  rw [sub_eq_add_neg]
  exact (ExplicitBounds_1.coefficient_height_add_le _ _).trans (by rw [ExplicitBounds_1.coefficient_height_neg])

theorem coefficient_height_sum_le_3 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, ExplicitBounds_1.coefficient_height (f i) ≤ B) : ExplicitBounds_1.coefficient_height (∑ i ∈ t, f i) ≤ t.card * B :=
  (ExplicitBounds_1.coefficient_height_sum_le_2 _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem total_degree_sum_le_1 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem coefficient_height_rename_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ExplicitBounds_1.coefficient_height (rename f P) = ExplicitBounds_1.coefficient_height P := by
  classical
  unfold ExplicitBounds_1.coefficient_height
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2.PolynomialDegree_2

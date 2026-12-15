module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

namespace prime_iterate_derivative_identity

theorem iterate_succ_apply_3 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem iterate_succ_apply_1 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem iterated_derivation_product_formula {R : Type*} [CommRing R] (d : R → R) (log_height_add_le_of_finrank_le : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply_3, ih, log_height_add_le_of_finrank_le, iterate_succ_apply_3, iterate_succ_apply_3]

theorem iterate_derivation_mul {R : Type*} [CommRing R] (d : R → R) (log_height_add_le_of_finrank_le : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ weighted_polynomial_degree ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose weighted_polynomial_degree.1 • (d^[weighted_polynomial_degree.1] x * d^[weighted_polynomial_degree.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d log_height_add_le_of_finrank_le) F s
  have aeval_smul_of_homogeneous_2 : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d log_height_add_le_of_finrank_le) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (iterate_succ_apply_3 d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, iterate_succ_apply_3, ih, hsum]
    simp only [aeval_smul_of_homogeneous_2, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun weighted_polynomial_degree hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem iterate_prime_leibniz {R : Type*} [CommRing R] (d : R → R) (log_height_add_le_of_finrank_le : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [iterate_derivation_mul d log_height_add_le_of_finrank_le hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij eva_108
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at eva_108
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def auxiliary_coefficient_transform (f : auxiliary_coefficient_polynomial p) : auxiliary_coefficient_polynomial p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem coeff_auxiliary_coefficient_transform (f : auxiliary_coefficient_polynomial p) (n : ℕ) : (auxiliary_coefficient_transform p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [auxiliary_coefficient_transform, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem coeff_partial_add (f g : auxiliary_coefficient_polynomial p) : auxiliary_coefficient_transform p (f + g) = auxiliary_coefficient_transform p f + auxiliary_coefficient_transform p g := by
  ext n
  simp only [coeff_auxiliary_coefficient_transform, Polynomial.coeff_add, map_add]

theorem coeff_partial_mul (f g : auxiliary_coefficient_polynomial p) :
    auxiliary_coefficient_transform p (f * g) = auxiliary_coefficient_transform p f * g + f * auxiliary_coefficient_transform p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coeff_auxiliary_coefficient_transform, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem coeff_partial_const (q : local_pair_relation p) : auxiliary_coefficient_transform p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [coeff_auxiliary_coefficient_transform, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem coeff_partial_var : auxiliary_coefficient_transform p (Polynomial.X : auxiliary_coefficient_polynomial p) = 0 := by
  ext n
  rw [coeff_auxiliary_coefficient_transform, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem derivative_polynomial_factorization (f : auxiliary_coefficient_polynomial p) : auxiliary_polynomial_transform_3 p b f =
    auxiliary_coefficient_transform p f - Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem auxiliary_transform_add (f g : auxiliary_coefficient_polynomial p) : auxiliary_polynomial_transform_3 p b (f + g) = auxiliary_polynomial_transform_3 p b f + auxiliary_polynomial_transform_3 p b g := by
  rw [derivative_polynomial_factorization, derivative_polynomial_factorization, derivative_polynomial_factorization, coeff_partial_add, Polynomial.derivative_add]
  ring

theorem aux_derivation_mul (f g : auxiliary_coefficient_polynomial p) : auxiliary_polynomial_transform_3 p b (f * g) = auxiliary_polynomial_transform_3 p b f * g + f * auxiliary_polynomial_transform_3 p b g := by
  rw [derivative_polynomial_factorization, derivative_polynomial_factorization, derivative_polynomial_factorization, coeff_partial_mul, Polynomial.derivative_mul]
  ring

theorem auxiliary_transform_const (q : local_pair_relation p) : auxiliary_polynomial_transform_3 p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [derivative_polynomial_factorization, coeff_partial_const, Polynomial.derivative_C, mul_zero, sub_zero]

theorem aux_derivation_var : auxiliary_polynomial_transform_3 p b Polynomial.X = -Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [derivative_polynomial_factorization, coeff_partial_var, Polynomial.derivative_X, mul_one, zero_sub]

theorem iterate_local_pair_relation (n : ℕ) (q : local_pair_relation p) :
    (auxiliary_polynomial_transform_3 p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply_3, ih, auxiliary_transform_const, iterate_succ_apply_3]

theorem auxiliary_transform_iterate_formula (c q : local_pair_relation p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply_3, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      iterate_succ_apply_3]

theorem pderiv_var_pow_succ (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : local_pair_relation p) = ((m : local_pair_relation p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem iterate_pderiv_var_pow (m : ℕ) :
    (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[m] (X 0 ^ m) = (m.factorial : local_pair_relation p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply_1, pderiv_var_pow_succ, auxiliary_transform_iterate_formula p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem pderiv_twice_var (i : Fin 2) : pderiv 0 (pderiv 0 (X i : local_pair_relation p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem auxiliary_transform_iterate_vanishes (q : local_pair_relation p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (preserves_product_and_polynomial p) (local_pair_relation p) (local_pair_relation p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [iterate_succ_apply_1, iterate_succ_apply_1, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem factorial_pred_prime_eq_neg_one : (((p - 1).factorial : ℕ) : local_pair_relation p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : preserves_product_and_polynomial p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (preserves_product_and_polynomial p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : local_pair_relation p) = C (((p - 1).factorial : ℕ) : preserves_product_and_polynomial p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem choose_smul_eq_zero (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : auxiliary_coefficient_polynomial p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : preserves_product_and_polynomial p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (preserves_product_and_polynomial p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : auxiliary_coefficient_polynomial p) = Polynomial.C (C ((p.choose k : ℕ) : preserves_product_and_polynomial p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem auxiliary_transform_iterate_add (x y : auxiliary_coefficient_polynomial p) :
    (auxiliary_polynomial_transform_3 p b)^[p] (x + y) = (auxiliary_polynomial_transform_3 p b)^[p] x + (auxiliary_polynomial_transform_3 p b)^[p] y :=
  iterated_derivation_product_formula (auxiliary_polynomial_transform_3 p b) (auxiliary_transform_add p b) p x y

theorem prime_iterate_leibniz (x y : auxiliary_coefficient_polynomial p) :
    (auxiliary_polynomial_transform_3 p b)^[p] (x * y) = (auxiliary_polynomial_transform_3 p b)^[p] x * y + x * (auxiliary_polynomial_transform_3 p b)^[p] y :=
  iterate_prime_leibniz (auxiliary_polynomial_transform_3 p b) (auxiliary_transform_add p b) (aux_derivation_mul p b) p Fact.out (choose_smul_eq_zero p) x y

theorem auxiliary_transform_iterate_const_eq_zero (q : local_pair_relation p) : (auxiliary_polynomial_transform_3 p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [iterate_local_pair_relation, auxiliary_transform_iterate_vanishes p _ (by simp), map_zero]
  next bracket_quadratic_form_le definable_formula_exists_arrays h1 h2 => rw [map_add Polynomial.C bracket_quadratic_form_le definable_formula_exists_arrays, auxiliary_transform_iterate_add, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), prime_iterate_leibniz, h, iterate_local_pair_relation,
      auxiliary_transform_iterate_vanishes p _ (pderiv_twice_var p i), map_zero, zero_mul, mul_zero, add_zero]

theorem iterate_aux_derivation_var : (auxiliary_polynomial_transform_3 p b)^[p] Polynomial.X = Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := iterate_succ_apply_1 (auxiliary_polynomial_transform_3 p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : preserves_product_and_polynomial p) * X 1 ^ p) : local_pair_relation p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, aux_derivation_var, ← Polynomial.C_neg, iterate_local_pair_relation, ← neg_mul, auxiliary_transform_iterate_formula p _ _ hc,
    iterate_pderiv_var_pow, factorial_pred_prime_eq_neg_one, mul_neg_one, neg_neg]

theorem iterate_aux_derivation_pow (n : ℕ) : (auxiliary_polynomial_transform_3 p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : preserves_product_and_polynomial p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : auxiliary_coefficient_polynomial p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, auxiliary_transform_iterate_const_eq_zero]
  | succ n ih =>
    rw [pow_succ, prime_iterate_leibniz, ih, iterate_aux_derivation_var, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end prime_iterate_derivative_identity

theorem polynomial_specialization_5 : prime_iterate_derivative_identity := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [prime_iterate_derivative_identity.auxiliary_transform_iterate_add, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, prime_iterate_derivative_identity.prime_iterate_leibniz, prime_iterate_derivative_identity.auxiliary_transform_iterate_const_eq_zero,
      prime_iterate_derivative_identity.iterate_aux_derivation_pow, Polynomial.derivative_C_mul]
    ring

end w_arith.Roth_1.NaturalScalarFamilyCondition

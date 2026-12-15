module
public import P.DyadicScaleBounds_M53251
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem int_cast_pow_char {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

theorem nat_cast_pow_char {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := int_cast_pow_char (p := p) (R := R) (n : ℤ)
  simpa using h

theorem pderiv_expand_first {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring

theorem pderiv_map_2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]

theorem pderiv_pow_char_eq_zero (i : Fin 2) (f : local_pair_relation p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem map_expand_eq_pow_of_char {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, int_cast_pow_char]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]

theorem mul_frobenius_quotient (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * bivariate_transform p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, map_expand_eq_pow_of_char, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [bivariate_transform, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

theorem pderiv_frobenius_quotient (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (local_relation_of_bivariate p Ψ) = X 0 ^ (p - 1) * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p - local_pair_of_polynomial p Ψ ^ (p - 1) * pderiv 0 (local_pair_of_polynomial p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have int_109 : pderiv 0 (bivariate_transform p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (mul_frobenius_quotient (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      pderiv_expand_first, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [local_relation_of_bivariate, local_pair_of_polynomial, pderiv_map_2, int_109, map_sub, map_mul, map_pow, map_X, map_expand_eq_pow_of_char]

theorem auxiliary_transform_linear_polynomial (b : ℕ) (u v : local_pair_relation p) :
    auxiliary_polynomial_transform_3 p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : preserves_product_and_polynomial p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [auxiliary_polynomial_transform_3, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring

theorem weighted_homogeneous_reduction {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Ψ d) :
    (local_pair_of_polynomial p Ψ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) d := by
  intro m hm
  rw [local_pair_of_polynomial, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl

theorem frobenius_weighted_euler {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Ψ δ) :
    (a : local_pair_relation p) * X 0 ^ p * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p + (b : local_pair_relation p) * X 1 ^ p * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p =
      (δ : local_pair_relation p) * local_pair_of_polynomial p Ψ ^ p := by
  have h := (weighted_homogeneous_reduction (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, w_arith.Roth_1.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, nat_cast_pow_char] at h2
  linear_combination h2

theorem polynomial_transform_property : auxiliary_degree_condition_2 := by
  intro p _ a b δ Ψ
  have hc := pderiv_frobenius_quotient (p := p) Ψ
  have ten_101 : local_pair_of_polynomial p Ψ ^ p = local_pair_of_polynomial p Ψ ^ (p - 1) * local_pair_of_polynomial p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : local_pair_relation p, pderiv 0 (C (b : preserves_product_and_polynomial p) * X 1 ^ p * f) = C (b : preserves_product_and_polynomial p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, pderiv_pow_char_eq_zero, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : local_pair_relation p, pderiv 0 (C (a : preserves_product_and_polynomial p) * X 0 ^ p * f) = C (a : preserves_product_and_polynomial p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, pderiv_pow_char_eq_zero, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [auxiliary_coeff_poly, auxiliary_transform_linear_polynomial, pderiv_pow_char_eq_zero, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : local_pair_relation p := C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) with hl
    set m' : local_pair_relation p := C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) with hm
    have hD : residue_auxiliary_polynomial_1 p a b l m Ψ = Polynomial.C (l' * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p + m' * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Ψ) -
          m' * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Ψ)) := by
      simp only [residue_auxiliary_polynomial_1, auxiliary_coeff_poly, auxiliary_polynomial_coefficient, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p + m' * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, pderiv_pow_char_eq_zero, hl, hm, pderiv_C, smul_zero, add_zero]
    have wed_100 : pderiv 0 (l' * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Ψ) - m' * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Ψ)) =
        l' * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * pderiv 0 (local_relation_of_bivariate p Ψ)) - m' * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * pderiv 0 (local_relation_of_bivariate p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, pderiv_pow_char_eq_zero, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : preserves_product_and_polynomial p) * X 0 ^ p * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p + C (b : preserves_product_and_polynomial p) * X 1 ^ p * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p =
        C (δ : preserves_product_and_polynomial p) * local_pair_of_polynomial p Ψ ^ p := by
      simpa only [map_natCast] using frobenius_weighted_euler (p := p) hΨ
    refine ⟨-(l' * (C (b : preserves_product_and_polynomial p) * X 1 ^ p) * pderiv 0 (local_pair_of_polynomial p Ψ)) +
      m' * (C (a : preserves_product_and_polynomial p) * X 0 ^ p) * pderiv 0 (local_pair_of_polynomial p Ψ) - m' * X 0 ^ (p - 1) * C (δ : preserves_product_and_polynomial p) * local_pair_of_polynomial p Ψ, ?_⟩
    rw [hD, auxiliary_transform_linear_polynomial, hu, wed_100, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : preserves_product_and_polynomial p) * ten_101

end

end w_arith.Roth_1.NaturalScalarFamilyCondition

import P.WeightedNormMulLe_M80082

noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace polynomial_relation_condition_84

variable (p : ℕ) [hp : Fact p.Prime]

def integral_bivariate_polynomial : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem bind_witt_polynomial_one {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem constant_prime_ne_zero {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem witt_addition_identity : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bind_witt_polynomial_one] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem prime_mul_carry_polynomial : C (p : ℤ) * integral_bivariate_polynomial p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_addition_identity p)
  simpa [integral_bivariate_polynomial] using h

theorem witt_add_one_formula : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (integral_bivariate_polynomial p) := by
  apply mul_left_cancel₀ (constant_prime_ne_zero p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (prime_mul_carry_polynomial p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination witt_addition_identity p - h

theorem witt_mul_second_coordinate : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (constant_prime_ne_zero p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bind_witt_polynomial_one] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem witt_neg_one_eq_neg_variable (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (constant_prime_ne_zero p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [bind_witt_polynomial_one] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem witt_add_coeff_one {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (integral_bivariate_polynomial p) := by
  rw [WittVector.add_coeff, witt_add_one_formula]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have wed_100 : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [wed_100]
  rfl

theorem witt_mul_coeff_one {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, witt_mul_second_coordinate]
  simp [WittVector.peval]

theorem neg_coeff_one_of_odd_prime (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, witt_neg_one_eq_neg_variable p hp2]
  simp [WittVector.peval]

theorem carry_polynomial_eval_eq {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (a b : S) :
    aeval ![a, b] (compare_local_sections p) = aeval ![a, b] (integral_bivariate_polynomial p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (padic_matrix_set_transform p) →ₐ[padic_matrix_set_transform p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, witt_add_coeff_one] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, compare_local_sections] at h ⊢
  exact h.symm

theorem local_sections_eq_map : compare_local_sections p = map (algebraMap ℤ (padic_matrix_set_transform p)) (integral_bivariate_polynomial p) := by
  have h := carry_polynomial_eval_eq (p := p) (S := MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (padic_matrix_set_transform p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := padic_matrix_set_transform p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem witt_polynomial_homogeneous : (integral_bivariate_polynomial p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← prime_mul_carry_polynomial] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end polynomial_relation_condition_84

theorem polynomial_relation_identity : polynomial_relation_condition_84 := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, polynomial_relation_condition_84.neg_coeff_one_of_odd_prime hp2 x⟩⟩
  · rw [polynomial_relation_condition_84.local_sections_eq_map]
    exact (polynomial_relation_condition_84.witt_polynomial_homogeneous p).map _
  · rw [polynomial_relation_condition_84.witt_add_coeff_one, polynomial_relation_condition_84.carry_polynomial_eval_eq]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (padic_matrix_set_transform p) S), ← map_natCast (algebraMap (ZMod p) (padic_matrix_set_transform p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [polynomial_relation_condition_84.witt_mul_coeff_one, hS]
    ring

end w_arith.Flat.LieFactorIsomorphism

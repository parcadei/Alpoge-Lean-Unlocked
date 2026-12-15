import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

namespace binary_form_shear_laws

variable {R : Type} [CommRing R]

lemma polynomial_specialization_variable_zero (j : R) : finite_polynomial_system_estimate j (X 0) = X 0 - C j * X 1 := by
  simp [finite_polynomial_system_estimate]

lemma shear_second_var (j : R) : finite_polynomial_system_estimate j (X 1) = X 1 := by
  simp [finite_polynomial_system_estimate]

lemma polynomial_estimate_constant (j a : R) : finite_polynomial_system_estimate j (C a) = C a := by
  simp [finite_polynomial_system_estimate, algebraMap_eq]

lemma shear_add (j : R) (p q : MvPolynomial (Fin 2) R) : finite_polynomial_system_estimate j (p + q) = finite_polynomial_system_estimate j p + finite_polynomial_system_estimate j q := by
  simp [finite_polynomial_system_estimate]

lemma polynomial_estimate_mul (j : R) (p q : MvPolynomial (Fin 2) R) : finite_polynomial_system_estimate j (p * q) = finite_polynomial_system_estimate j p * finite_polynomial_system_estimate j q := by
  simp [finite_polynomial_system_estimate]

lemma aeval_ternary_specialization (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eval_shear_translate (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    eval_bivariate (finite_polynomial_system_estimate j G) (x + j * y) y = eval_bivariate G x y := by
  unfold eval_bivariate finite_polynomial_system_estimate
  rw [aeval_ternary_specialization]
  congr 2
  funext i
  fin_cases i <;> simp

lemma eval_translated_bivariate (j : R) (G : MvPolynomial (Fin 2) R) :
    eval_bivariate (finite_polynomial_system_estimate j G) 0 1 = eval_bivariate G (-j) 1 := by
  have h := eval_shear_translate j G (-j) 1
  simpa using h

lemma homogeneous_coordinate_transform_1 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (finite_polynomial_system_estimate j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold finite_polynomial_system_estimate
  exact h

lemma map_coordinate_reindex {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (finite_polynomial_system_estimate j G) = finite_polynomial_system_estimate (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomial_estimate_constant]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_estimate_mul, map_mul, hp, map_mul, polynomial_estimate_mul, map_X]
    fin_cases n <;> simp [polynomial_specialization_variable_zero, shear_second_var]

lemma inverse_translation_first_variable (j : R) : finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j (X 0)) = X 0 := by
  rw [polynomial_specialization_variable_zero]
  simp [finite_polynomial_system_estimate, algebraMap_eq]

lemma negative_shift_cancels_shift (j : R) (G : MvPolynomial (Fin 2) R) : finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomial_estimate_constant]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_estimate_mul, polynomial_estimate_mul, hp]
    fin_cases n
    · show p * finite_polynomial_system_estimate (-j) (finite_polynomial_system_estimate j (X 0)) = p * X 0
      rw [inverse_translation_first_variable]
    · simp [shear_second_var]

end binary_form_shear_laws

open binary_form_shear_laws in
theorem ridout_polynomial_bound_1 : w_arith.ridout_form_condition.binary_form_shear_laws := by
  intro R _ j G
  exact ⟨homogeneous_coordinate_transform_1 j G, eval_shear_translate j G, eval_translated_bivariate j G,
    fun S _ f => map_coordinate_reindex f j G, negative_shift_cancels_shift j G⟩

end w_arith.ridout_form_condition

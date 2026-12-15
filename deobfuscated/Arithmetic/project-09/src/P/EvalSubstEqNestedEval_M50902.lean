import P.ReflectedPolynomialDerivationBound_M68923

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial AmpleCotangent_1.PolynomialHeights

private theorem eval_aeval_eq_aeval_eval_2 {F : Type} [CommRing F] {κ : Type} {q : ℕ} (t : Fin q → F)
    (f : κ → MvPolynomial (Fin q) F) (p : MvPolynomial κ F) :
    eval t (aeval f p) = aeval (fun v => eval t (f v)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

private theorem eval_subst_eq_nested_eval {F : Type} [CommRing F] {q : ℕ} (t : Fin q → F) (G : Matrix (Fin q) (Fin q) F)
    (p : MvPolynomial (Fin q) F) : eval t (subst G p) = eval (fun i => ∑ j, G i j * t j) p := by
  rw [subst, eval_aeval_eq_aeval_eval_2, ← coe_aeval_eq_eval]
  exact congrArg (fun f => aeval f p) (funext fun i => by simp)

open Classical in
private theorem eval_coset_polynomial {F τ : Type} [Field F] {Λ : Set τ} (s : CosetPolynomialFamily F Λ) (z : τ → F) {q : ℕ}
    (w : Fin q → τ → F) (b : τ) (a : Fin s.N) (t : Fin q → F) :
    eval t (reflected_polynomial_derivation_bound s z w b a) = s.value_1 a b z fun l => ∑ j, w j l * t j := by
  rw [reflected_polynomial_derivation_bound, eval_aeval_eq_aeval_eval_2, CosetPolynomialFamily.value_1]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun v => ?_)
  rcases v with l | l
  · simp
  · by_cases hl : l ∈ Λ <;> simp [hl, div_eq_inv_mul, mul_comm]

private theorem aeval_coordinate_minor {F : Type} [CommRing F] {κ : Type} {q : ℕ} (z : κ → F) (w : Fin q → κ → F)
    (p : κ × κ) (t : Fin q → F) :
    eval t (coordinate_minor_polynomial_1 z w p) = z p.1 * ∑ j, w j p.2 * t j - z p.2 * ∑ j, w j p.1 * t j := by
  simp [coordinate_minor_polynomial_1]

private theorem homogeneous_linear_combination_1 {F ι τ : Type} [Field F] [Fintype τ] {ρ : ι → MvPolynomial τ F} {z : τ → F} {q : ℕ}
    {y : Fin q → τ → F} (hy : ∀ j, HomogeneousOppositeMap ρ z (y j)) (w : Fin q → F) :
    HomogeneousOppositeMap ρ z fun l => ∑ k, y k l * w k := by
  intro i
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  calc ∑ l, y k l * w k * aeval z (pderiv l (ρ i)) = w k * ∑ l, y k l * aeval z (pderiv l (ρ i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hy k i, mul_zero]

private theorem sum_affine_transpose {F : Type} [CommRing F] {κ : Type} {q : ℕ} (z : κ → F) (y : Fin q → κ → F)
    (G : Matrix (Fin q) (Fin q) F) (c t : Fin q → F) (l : κ) :
    ∑ j, (∑ k, G j k • y k + c j • z) l * t j =
      ∑ k, y k l * ∑ j, G.transpose k j * t j + (∑ j, c j * t j) * z l := by
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun j k => G j k * y k l * t j)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem multivariate_polynomial_identity_7 : number_field_absolute_value_condition_86 := by
  intro F ι τ _ _ _ Λ ρ s z q y G c b hs hy
  have : Infinite F := CharZero.infinite F
  refine ⟨fun a => MvPolynomial.funext fun t => ?_, fun p => MvPolynomial.funext fun t => ?_⟩
  · rw [eval_subst_eq_nested_eval, eval_coset_polynomial, eval_coset_polynomial]
    have h_loc_24996 : (fun l => ∑ j, (∑ k, G j k • y k + c j • z) l * t j) =
        (fun l => ∑ k, y k l * ∑ j, G.transpose k j * t j) + (∑ j, c j * t j) • z := by
      funext l
      rw [sum_affine_transpose]
      simp
    rw [h_loc_24996]
    exact hs.split_coordinate_poly _ (homogeneous_linear_combination_1 hy _) a b _
  · rw [eval_subst_eq_nested_eval, aeval_coordinate_minor, aeval_coordinate_minor, sum_affine_transpose, sum_affine_transpose]
    ring

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

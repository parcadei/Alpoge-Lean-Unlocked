module
public import P.ExistsHermitianQuadraticPotential_M40740

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace PolynomialDegree_5
open MvPolynomial

def binary_linear_substitution (α β γ δ : ℚ) : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1 :=
  aeval ![C α * X 0 + C β * X 1, C γ * X 0 + C δ * X 1]

theorem linear_change_comp_eq_id (α β γ δ α' β' γ' δ' : ℚ) (h₁ : α * α' + β * γ' = 1) (h₂ : α * β' + β * δ' = 0)
    (h₃ : γ * α' + δ * γ' = 0) (h₄ : γ * β' + δ * δ' = 1) :
    (binary_linear_substitution α' β' γ' δ').comp (binary_linear_substitution α β γ δ) = AlgHom.id ℚ BinaryPolynomial_1 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [binary_linear_substitution, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Matrix.cons_val_one]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₁ + x 1 * h₂
  · simp only [binary_linear_substitution, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
      aeval_C, algebraMap_eq, aeval_X]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₃ + x 1 * h₄

def linear_change_equiv (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 :=
  AlgEquiv.ofAlgHom (binary_linear_substitution α β γ δ)
    (binary_linear_substitution (δ / (α * δ - β * γ)) (-β / (α * δ - β * γ)) (-γ / (α * δ - β * γ))
      (α / (α * δ - β * γ)))
    (linear_change_comp_eq_id _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))
    (linear_change_comp_eq_id _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))

theorem polynomial_transform_eq (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) (p : BinaryPolynomial_1) :
    linear_change_equiv α β γ δ h p = binary_linear_substitution α β γ δ p := rfl

theorem degree_of_missing_square_le_one (p₁ p₂ p₃ p₄ p₅ : ℚ) :
    degreeOf 0 (C p₁ * (X 0 * X 1) + C p₂ * X 1 ^ 2 + C p₃ * X 0 + C p₄ * X 1 + C p₅ : BinaryPolynomial_1) ≤ 1 := by
  have h_loc_24386 : degreeOf 0 (X 0 : BinaryPolynomial_1) ≤ 1 := by simp
  have hX1 : degreeOf 0 (X 1 : BinaryPolynomial_1) = 0 := degreeOf_X_of_ne (by decide)
  have h_ne_zero_719 : degreeOf 0 (X 1 ^ 2 : BinaryPolynomial_1) = 0 := degreeOf_X_pow_of_ne 2 (by decide)
  have hC : ∀ a : ℚ, degreeOf 0 (C a : BinaryPolynomial_1) = 0 := fun a => degreeOf_C a 0
  have hmul : ∀ p q : BinaryPolynomial_1, degreeOf 0 (p * q) ≤ degreeOf 0 p + degreeOf 0 q := degreeOf_mul_le 0
  have log_height_add_le_of_finrank_le : ∀ p q : BinaryPolynomial_1, degreeOf 0 (p + q) ≤ max (degreeOf 0 p) (degreeOf 0 q) :=
    degreeOf_add_le 0
  have h₁ : degreeOf 0 (C p₁ * (X 0 * X 1) : BinaryPolynomial_1) ≤ 1 :=
    (hmul _ _).trans (by have := hmul (X 0) (X 1); rw [hC]; omega)
  have h₂ : degreeOf 0 (C p₂ * X 1 ^ 2 : BinaryPolynomial_1) ≤ 1 := (hmul _ _).trans (by rw [hC, h_ne_zero_719]; omega)
  have h₃ : degreeOf 0 (C p₃ * X 0 : BinaryPolynomial_1) ≤ 1 := (hmul _ _).trans (by rw [hC]; omega)
  have h₄ : degreeOf 0 (C p₄ * X 1 : BinaryPolynomial_1) ≤ 1 := (hmul _ _).trans (by rw [hC, hX1]; omega)
  refine (log_height_add_le_of_finrank_le _ _).trans (max_le ((log_height_add_le_of_finrank_le _ _).trans (max_le ((log_height_add_le_of_finrank_le _ _).trans (max_le
    ((log_height_add_le_of_finrank_le _ _).trans (max_le h₁ h₂)) h₃)) h₄)) (by rw [hC]; omega))

theorem quadratic_linear_substitution (A B C' D E G α β γ δ : ℚ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    binary_linear_substitution α β γ δ (exists_hermitian_quadratic_potential A B C' D E G) =
      C (2 * A * α * β + B * (α * δ + β * γ) + 2 * C' * γ * δ) * (X 0 * X 1) +
        C (A * β ^ 2 + B * β * δ + C' * δ ^ 2) * X 1 ^ 2 + C (D * α + E * γ) * X 0 +
        C (D * β + E * δ) * X 1 + C G := by
  simp only [exists_hermitian_quadratic_potential, binary_linear_substitution, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]
  linear_combination x 0 ^ 2 * hz

theorem hermitian_potential_support (A B C' D E G α β γ δ : ℚ) (dif_105 : α * δ - β * γ ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    binary_value_condition_2 (exists_hermitian_quadratic_potential A B C' D E G) admissible_support_index := by
  refine ⟨linear_change_equiv α β γ δ dif_105, 0, ?_, ?_, ?_⟩
  · simp [energy_gap_le_perturbed_norm_sq, ev, polynomial_transform_eq, binary_linear_substitution]
  · rw [polynomial_transform_eq, quadratic_linear_substitution A B C' D E G α β γ δ hz]
    exact degree_of_missing_square_le_one _ _ _ _ _
  · intro c hc
    refine ⟨0, fun t ht => ?_⟩
    simp only [energy_gap_le_perturbed_norm_sq, ev, polynomial_transform_eq, binary_linear_substitution, aeval_X, admissible_support_index, Set.mem_ofPred_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_add,
      map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> positivity

end PolynomialDegree_5
end w_arith.Deduction_1.BinaryValues_1

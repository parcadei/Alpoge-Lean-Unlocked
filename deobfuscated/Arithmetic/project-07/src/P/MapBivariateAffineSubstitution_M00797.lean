module
public import P.TotalDegreeAevalLeOfWeightedHomogeneou_M59397

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace PolynomialCoordinates_3
open MvPolynomial

variable {K : Type*} [Field K]

def bivariate_affine_subst (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def binary_affine_substitution (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem affine_subst_inverse {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    bivariate_affine_subst α α' b b' (binary_affine_substitution α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (bivariate_affine_subst α α' b b').comp (binary_affine_substitution α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [bivariate_affine_subst, binary_affine_substitution]
      linear_combination X 0 * hinv
    · simp [bivariate_affine_subst, binary_affine_substitution]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem inverse_affine_subst {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    binary_affine_substitution α α' b b' (bivariate_affine_subst α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (binary_affine_substitution α α' b b').comp (bivariate_affine_subst α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [bivariate_affine_subst, binary_affine_substitution]
      linear_combination (X 0 + C b) * hinv
    · simp [bivariate_affine_subst, binary_affine_substitution]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem affine_subst_shift (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    bivariate_affine_subst α α' b b' (shift b b' G) = bivariate_affine_subst α α' 0 0 G := by
  have key : (bivariate_affine_subst α α' b b').comp (shift b b') = bivariate_affine_subst α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [bivariate_affine_subst, shift]
  exact congrArg (fun φ => φ G) key

theorem affine_subst_swap (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    bivariate_affine_subst α α' b b' (rename (Equiv.swap 0 1) G) = bivariate_affine_subst α' α b' b G := by
  simp only [bivariate_affine_subst, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem map_bivariate_affine_substitution {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (bivariate_affine_subst α α' b b' G) = bivariate_affine_subst (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [bivariate_affine_subst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [bivariate_affine_subst]

end PolynomialCoordinates_3
end w_arith.Deduction_1.BinaryValues_1

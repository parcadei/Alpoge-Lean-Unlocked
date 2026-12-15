import Mathlib
import P.SmallParameterValuation_M38332
import P.ArithmeticAction_M22590
import P.NoetherianSetSystem_M14070

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1

open UpperHalfPlane EllipticFunctionArithmetic

noncomputable section

def exists_ring_maps_with_nilpotent_images : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exists_ring_maps_with_nilpotent_images k x

def exists_integral_lift_of_integer (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def has_normalized_inverse_data (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (exists_ring_maps_with_nilpotent_images 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def BoundedCoefficientFamily (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * has_normalized_inverse_data n δ B e A D) ^ exists_integral_lift_of_integer B

def complex_polynomial_ideal_degree_condition {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def ideal_locus_condition {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def complex_size_condition (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = modular_function τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def projective_point_field_condition {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (EllipticFunctionArithmetic.C.NoetherianSetSystem t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, IsCM_1 (x i) → complex_size_condition X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ IsCM_1 (x i) → complex_polynomial_relation N (x i) (x k) → (N : ℝ) ≤ X

def erdos_szemeredi_condition_1 : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → complex_polynomial_ideal_degree_condition δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → coordinate_ideal_condition_1 {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (bounded_coordinate_locus p i k i' k' X).Finite ∧
          ((bounded_coordinate_locus p i k i' k' X).ncard : ℝ) ≤
            (exists_ring_maps_with_nilpotent_images 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def complex_ideal_zero_locus_1 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_zero_locus_of_ideal p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ valuation_sequence_condition_2 x i k ∧ valuation_sequence_condition_2 x i' k'}

def square_corner_polynomial_hypothesis_1 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (EllipticFunctionArithmetic.C.NoetherianSetSystem t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ → Module.finrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → complex_polynomial_ideal_degree_condition δ p →
      ideal_locus_condition (K₀ : Set ℂ) p → complex_ideal_condition p →
        (complex_ideal_zero_locus_1 p).Finite ∧ ((complex_ideal_zero_locus_1 p).ncard : ℝ) ≤ has_normalized_inverse_data n δ B e A D ∧
          ∀ x ∈ complex_ideal_zero_locus_1 p, projective_point_field_condition K₀ (has_normalized_inverse_data n δ B e A D) (BoundedCoefficientFamily n δ B e A D) x

def erdos_szemeredi_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (EllipticFunctionArithmetic.C.NoetherianSetSystem t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ → Module.finrank (EllipticFunctionArithmetic.C.NoetherianSetSystem t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → complex_polynomial_ideal_degree_condition δ p →
      ideal_locus_condition (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ complex_zero_locus_of_ideal p, ∃ y ∈ complex_zero_locus_of_ideal p, x i ≠ y i) → (∃ x ∈ complex_zero_locus_of_ideal p, ∃ y ∈ complex_zero_locus_of_ideal p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ complex_zero_locus_of_ideal p, ¬ complex_polynomial_relation N (x i) (x k)) →
        {x | x ∈ complex_zero_locus_of_ideal p ∧ IsCM_1 (x i) ∧ IsCM_1 (x k)}.Finite ∧
          (({x | x ∈ complex_zero_locus_of_ideal p ∧ IsCM_1 (x i) ∧ IsCM_1 (x k)}.ncard : ℕ) : ℝ) ≤ has_normalized_inverse_data n δ B e A D ∧
            ∀ x ∈ complex_zero_locus_of_ideal p, IsCM_1 (x i) → IsCM_1 (x k) →
              projective_point_field_condition K₀ (has_normalized_inverse_data n δ B e A D) (BoundedCoefficientFamily n δ B e A D) x

theorem compatible_level_operator_bound (x : ℕ) : exists_ring_maps_with_nilpotent_images 0 x = x := rfl
theorem refinement_succ_eq_mul (k x : ℕ) : exists_ring_maps_with_nilpotent_images (k + 1) x = 2 ^ exists_ring_maps_with_nilpotent_images k x := rfl
theorem refinement_two_three : exists_ring_maps_with_nilpotent_images 2 3 = 256 := by decide
theorem complex_size_condition.is_cm_of_polynomial_condition {X : ℝ} {x : ℂ} (h : complex_size_condition X x) : IsCM_1 x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem ideal_locus_univ {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ideal_locus_condition Set.univ p := by
  unfold ideal_locus_condition
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end ContinuousDifferentiability_1

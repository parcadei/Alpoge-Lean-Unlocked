import Mathlib
import P.WittCoordinateLift_M28223

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic

open UpperHalfPlane ModularForm

noncomputable section

abbrev Alg_100 : Type := algebraicClosure ℚ ℂ

def modular_function (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def complex_polynomial_relation (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = modular_function τ ∧ y = modular_function τ'

def IsCM_1 (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = modular_function τ

def valuation_sequence_condition_2 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCM_1 (x i) else ∃ N : ℕ, complex_polynomial_relation N (x i) (x k)

def ideal_zero_locus {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def complex_zero_locus_of_ideal {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def complex_ideal_condition {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), IsCM_1 c → ∃ x ∈ ideal_zero_locus p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ ideal_zero_locus p, ¬ complex_polynomial_relation N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def SmallParameterValuation : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → complex_ideal_condition p →
        {x | x ∈ complex_zero_locus_of_ideal p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ valuation_sequence_condition_2 x i k ∧ valuation_sequence_condition_2 x i' k'}.Finite

def small_parameter_specialization_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ complex_zero_locus_of_ideal p ∧ ∀ i : Fin n, IsCM_1 (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ complex_zero_locus_of_ideal p, ∃ y ∈ complex_zero_locus_of_ideal p, x i ≠ y i) → (∃ x ∈ complex_zero_locus_of_ideal p, ∃ y ∈ complex_zero_locus_of_ideal p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ complex_zero_locus_of_ideal p, complex_polynomial_relation N (x i) (x k)

theorem modular_function_mul_discriminant (τ : ℍ) : modular_function τ * discriminant τ = E₄ τ ^ 3 := by
  unfold modular_function
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem modular_value_at_i_is_cm : IsCM_1 (modular_function UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem modular_function_self_relation (τ : ℍ) : complex_polynomial_relation 1 (modular_function τ) (modular_function τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem not_complex_relation_zero (x y : ℂ) : ¬ complex_polynomial_relation 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem univariate_zero_ideal_invariants (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        complex_ideal_condition (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ ideal_zero_locus (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end EllipticFunctionArithmetic

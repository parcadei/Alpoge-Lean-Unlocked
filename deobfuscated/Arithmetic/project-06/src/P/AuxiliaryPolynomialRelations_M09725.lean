import P.AdmissibleVertexLabels_M47063
import P.SmallIntegralBasis_M83699

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm Module
open Ari_102.Pri_101.PrimeSupport_2 (ex)

abbrev polynomial_parameter_space_1 (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def witt_lift_of_bivariate_polynomial {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (polynomial_parameter_space_1 r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def binary_polynomial_component {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure AuxiliaryPolynomialRelations_1 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (witt_lift_of_bivariate_polynomial r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  negligible_height_of_weight_bound : r * lie_hom_of_commutator s₀ ≤ o ∧ lie_hom_of_commutator n₀ ≤ o ∧ lie_hom_of_commutator M ≤ o ∧ ∀ i, lie_hom_of_commutator (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : lie_hom_of_commutator (z (.inl 0)) ≤ h + o ∧ lie_hom_of_commutator (z (.inl 1)) ≤ h + o ∧ h - o ≤ log_residue_norm (z (.inl 0))
  unit : r * lie_hom_of_commutator (z (.inl 2)) ≤ q * h - A + o ∧ lie_hom_of_commutator (z (.inl 3)) ≤ A + o
  local_exponent_sum_sub_correction : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ log_residue_norm (z (.inl 7))
  all : ∀ l, lie_hom_of_commutator (z l) ≤ (K + q + 1) * (h + o)

def number_field_height_bound_3 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + log_discriminant F))

def auxiliary_number_field_polynomial_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    number_field_height_bound_3 q r F H ≤ AbcStatement_1.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : polynomial_parameter_space_1 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      AuxiliaryPolynomialRelations_1 q r K (binary_polynomial_component j G) (AbcStatement_1.ht ((a : F) / b)) (local_polynomial_height_1 q G a b) A (number_field_height_bound_3 q r F H) z s₀ n₀ M

def uniform_polynomial_growth (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, polynomial_height_bound_5 B → vojta_bound_condition_3 (Φ B)

theorem factorial_dedekind_bound {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : polynomial_height_bound_5 B) (h₁ : uniform_polynomial_growth Φ)
    (h₂ : uniform_vojta_estimate) (h₃ : complexity_le_factorial_discriminant_bound) : vojta_uniform_bound (fun n => Φ B 3 (n + 1)) ∧
      vojta_bound_condition fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : vojta_uniform_bound fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, dedekind_factorial_bound h₃ h⟩

end w_arith.AllDegreesForm_1

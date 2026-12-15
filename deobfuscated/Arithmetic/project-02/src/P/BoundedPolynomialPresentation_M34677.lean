module
public import P.BoundedIntegralPolynomialData_M76093

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

structure BoundedPolynomialPresentation (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  total_degree_le_1 : ∀ i, (ρ i).totalDegree ≤ c
  total_degree_le_2 : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  translated_relation_sub_mem : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace BoundedPolynomialPresentation
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : BoundedPolynomialPresentation ι κ c p) (K : Type) [Field K]

def shift : AnalyticCoordinateData K 2 ι →ₐ[K] AnalyticCoordinateData K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  exists_universal_support_polynomial p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((aeval_witt_coordinates p K (S.η l)).coeff 0)

def iterated_polynomial_witt_lift : WittCoordinateLift p (ι ⊕ Option κ) (Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (exists_universal_support_polynomial p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((aeval_witt_coordinates p K (S.ρ i)).coeff 0)))

def exists_uniform_growth_exponent (A : AnalyticCoordinateData K 2 ι) : AnalyticCoordinateData K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((aeval_witt_coordinates p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)).coeff j))

def analytic_coordinate_ideal : Ideal (AnalyticCoordinateData K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (aeval_witt_coordinates p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(aeval_witt_coordinates p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end BoundedPolynomialPresentation

def bounded_presentation_principle (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : BoundedPolynomialPresentation ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : BoundedPolynomialPresentation ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def shift_preserves_weight_filtration : Prop := bounded_presentation_principle fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weight_filtration_1 p _ K τ γ,
    S.shift K A ∈ weight_filtration_1 p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def polynomial_reduction_condition_26 : Prop := bounded_presentation_principle fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weight_filtration_1 p _ K τ γ, S.exists_uniform_growth_exponent K A ∈ weight_filtration_1 p _ K τ (γ + 4 * c * t₀)

def growth_map_linear_and_commutes_with_mul : Prop := bounded_presentation_principle fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.exists_uniform_growth_exponent K) ∧
  ∀ h A, S.exists_uniform_growth_exponent K (padic_polynomial_hom p K h * A) = padic_polynomial_hom p K h * S.exists_uniform_growth_exponent K A

def polynomial_filtration_condition : Prop := bounded_presentation_principle fun ι _ _ _ _ p _ S K _ => ∀ x : WittCoordinateLift p ι K,
  witt_polynomial_system (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.exists_uniform_growth_exponent K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def witt_coeff_sub_mem_coordinate_ideal : Prop := bounded_presentation_principle fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((aeval_witt_coordinates p K (S.ρ i)).coeff j) - (aeval_witt_coordinates (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(aeval_witt_coordinates (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.analytic_coordinate_ideal K

def polynomial_product_condition : Prop := bounded_presentation_principle fun _ _ _ _ c p _ S K _ => p ≠ 2 → (aeval_witt_coordinates p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ bounded_coordinate_submodule p K S.ρ b, S.exists_uniform_growth_exponent K A ∈ analytic_coordinate_submodule p K S.ρ (b + (9 * c + 2))

def polynomial_elimination_property_6 : Prop := polynomial_section_condition → shift_preserves_weight_filtration → polynomial_reduction_condition_26
def polynomial_conversion_condition_5 : Prop := polynomial_section_condition → shift_preserves_weight_filtration → polynomial_filtration_condition
def polynomial_lifting_condition_9 : Prop := polynomial_section_condition → shift_preserves_weight_filtration → witt_coeff_sub_mem_coordinate_ideal → growth_map_linear_and_commutes_with_mul → polynomial_reduction_condition_26 →
  polynomial_product_condition

theorem polynomial_condition_of_matrix_vanishing (weight : shift_preserves_weight_filtration) (prime_measure_data_1 : growth_map_linear_and_commutes_with_mul) (relations : witt_coeff_sub_mem_coordinate_ideal)
    (degree : polynomial_elimination_property_6) (value : polynomial_conversion_condition_5) (scalar_mul_matrix_eq_zero : polynomial_lifting_condition_9) : polynomial_substitution_condition_5 := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : BoundedPolynomialPresentation ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(prime_measure_data_1 ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (prime_measure_data_1 ι κ c p S K).2,
    value facts weight ι κ c p S K, scalar_mul_matrix_eq_zero facts weight relations prime_measure_data_1 (degree facts weight) ι κ c p S K hp h₀⟩
  refine mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end w_arith.scalar_extension_condition_1.EffectiveForm_1

module
public import P.IndependentTriple_M16869

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def polynomial_local_condition : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ), Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ) (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, lie_hom_of_commutator (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 → TwistedHolomorphicRepresentation κ L y

def constant_coeff_ne_zero_of_norm_not_dvd : Prop := ∀ (F : Type) [Field F] [NumberField F] (d p : ℕ) [Fact p.Prime]
  (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (x : 𝓞 F),
  (∀ y, ∏ i, σ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) → ¬ (p : ℤ) ∣ Algebra.norm ℤ x →
    ∀ i, (σ i x).coeff 0 ≠ 0

def local_number_field_polynomial_bound : Prop :=
  (∀ (α β σ μ R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (q : β ⊕ Bool ⊕ μ × μ),
    map f (auxiliary_relation_polynomial den num e u a E mon q) = auxiliary_relation_polynomial (map f den) (fun l => map f (num l)) e u a E mon q) ∧
  ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (g : MvPolynomial (γ ⊕ α) ℤ),
    specialize (f ∘ c) g = map f (specialize c g)

def number_field_polynomial_condition_20 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (D : 𝓞 F) (T : ℝ), D ≠ 0 → lie_hom_of_commutator D ≤ T → ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ lie_hom_of_commutator ζ ≤ d * T + C * number_field_log_bound F ∧
    lie_hom_of_commutator (ζ * D) ≤ T + C * number_field_log_bound F ∧ d * T ≤ derivation_finset_prod (Algebra.norm ℤ (ζ * D)) + C * number_field_log_bound F

def local_number_field_polynomial_condition_1 : Prop := integer_log_size_infinite_place_laws → witt_variable_renaming_condition → number_field_polynomial_condition_20

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

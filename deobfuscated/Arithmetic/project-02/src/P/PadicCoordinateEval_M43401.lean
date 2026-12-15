module
public import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def vanishes_on_ideal_1 {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def place_selection_height {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def padic_coordinate_eval {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => 2) (x : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p)) (f : φ) : PrimeLocalAnalysis.padic_matrix_set_transform p :=
  (x (β f)).coeff 0 ^ p * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => x (z f i)) (R f)

def polynomial_ideal_relation {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p), vanishes_on_ideal_1 I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ζ => 2, (∀ f, R f ∈ weight_filtration_1 p _ _ 1 k) ∧ (∀ f, padic_coordinate_eval p z β R x₀ f ≠ 0) ∧
      ∀ x : WittCoordinateLift p ι (PrimeLocalAnalysis.padic_matrix_set_transform p), vanishes_on_ideal_1 I x → (∀ f, (x (β f)).coeff 0 ≠ 0) → ∀ f f', padic_coordinate_eval p z β R x f = padic_coordinate_eval p z β R x f'

def padic_number_field_polynomial_condition : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), polynomial_ideal_relation I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), number_field_log_bound F ≤ ρ * J → vanishes_on_ideal_1 I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        place_selection_height (fun f => t (β f)) a b < δ * J

def is_coordinate_ideal {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), vanishes_on_ideal_1 I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def weighted_ideal_condition_1 {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittCoordinateLift p (ι ⊕ ι') (PrimeLocalAnalysis.padic_matrix_set_transform p), vanishes_on_ideal_1 I x₀ →
    ∃ P R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => 2, P ∈ weight_filtration_1 p _ _ τ γ ∧ P ∈ weight_filtration_1 p _ _ 1 k ∧ R ∈ weight_filtration_1 p _ _ 1 k ∧
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : WittCoordinateLift p (ι ⊕ ι') (PrimeLocalAnalysis.padic_matrix_set_transform p), vanishes_on_ideal_1 I x →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) R

def arithmetic_polynomial_condition_29 : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    is_coordinate_ideal I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), number_field_log_bound F ≤ ρ * J →
        vanishes_on_ideal_1 I (Sum.elim (fun l => (x l : F)) t) → (∀ l, lie_hom_of_commutator (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        weighted_ideal_condition_1 I u k τ γ → derivation_finset_prod (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end w_arith.scalar_extension_condition_1

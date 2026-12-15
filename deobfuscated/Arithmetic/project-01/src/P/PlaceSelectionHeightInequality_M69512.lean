import P.ModelLiftingPrinciples_M26770

noncomputable section
namespace w_arith.Variants_1.number_field_valuation_comparison_condition_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm w_arith.AllDegreesForm_1
  w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (ht)
open w_arith.V.is_adapted_family (weighted_witt_fraction_bound)

def coefficient_condition : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, lie_hom_of_commutator (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * logarithmic_field_height F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * logarithmic_field_height F ∧
      lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ lie_hom_of_commutator (v b i) ≤ 2 * Real.log w

def arithmetic_polynomial_condition_6 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → weighted_witt_fraction_bound p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : parameter_index_type α β μ → witt_vector_ring p,
      witt_polynomial_weight_condition p n 3 k' x (auxiliary_relation_polynomial den num e E mon) (distinguished_sum_index u) (capped_power a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def polynomial_family_size_bound (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def place_selection_height_inequality : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logarithmic_field_height F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (g f) ≤ polynomial_family_size_bound ζ φ A C * J) ∧ ν ≤ polynomial_family_size_bound ζ φ A C * J ∧
      ν' ≤ polynomial_family_size_bound ζ φ A C * J ∧ U ≠ 0 ∧ lie_hom_of_commutator U ≤ polynomial_family_size_bound ζ φ A C * J ∧ M ≠ 0 ∧
      lie_hom_of_commutator M ≤ polynomial_family_size_bound ζ φ A C * logarithmic_field_height F ∧ lie_hom_of_commutator μ ≤ polynomial_family_size_bound ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + place_selection_height β a b / finrank ℚ F ≤ log_residue_norm U + polynomial_family_size_bound ζ φ A C * logarithmic_field_height F

def polynomial_bound_lift : Prop := bounded_trace_dual_denominator → integral_basis_independence_condition → coefficient_condition
def arithmetic_polynomial_condition_of_lift : Prop := GrowthDualityHypotheses → arithmetic_polynomial_condition_6
def polynomial_condition_of_effective_lift : Prop := height_inequality_condition → dominating_integral_linear_combination → finite_place_common_denominator → place_selection_height_inequality

end w_arith.Variants_1.number_field_valuation_comparison_condition_1

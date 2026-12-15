import P.IndependentTriple_M16869
import P.FiniteIndexData_M55195

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open AbcStatement_1 (ht)
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)

structure IntegralCoordinateHeightBounds {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  local_log_height : number_field_bound B F ≤ ρ * J
  small : ∀ g, lie_hom_of_commutator (c g) ≤ ρ * J
  size : ∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k
  det_den_ne_zero : eval_nested_mv_polynomial c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_nested_mv_polynomial c (z ∘ .inl) den * z (.inr l) = eval_nested_mv_polynomial c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ log_residue_norm M ≤ k * J

def relation_complexity_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), number_field_bound B F ≤ ρ * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lie_hom_of_commutator ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) → M ≠ 0 → log_residue_norm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p), IsUnit (σ M) ∧ k < p ∧
      witt_polynomial_weight_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def ModelLiftingPrinciples : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def ideal_parameter_bound : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      witt_homogeneous_certificate p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def model_lifting_polynomial_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 → 2 * logarithmic_field_height F ≤ X →
  ∃ a : 𝓞 F, lie_hom_of_commutator a ≤ X + 1 ∧ X - 1 ≤ log_residue_norm (1 + a * g)

def bounded_trace_dual_denominator : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ lie_hom_of_commutator δ ≤ 3 * logarithmic_field_height F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

def logarithmic_field_height_error_bound : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, lie_hom_of_commutator (y i) ≤ Y) →
    L + Y + C * logarithmic_field_height F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      lie_hom_of_commutator (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * logarithmic_field_height F ∧
      lie_hom_of_commutator (t b) ≤ 2 * Real.log w ∧ lie_hom_of_commutator (v b i) ≤ 2 * Real.log w

abbrev parameter_index_type (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def auxiliary_relation_polynomial {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (parameter_index_type α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def distinguished_sum_index {α β μ : Type} (u : α) : ℕ → parameter_index_type α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def capped_power (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def number_field_polynomial_condition_177 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_ring p)) (num : β → MvPolynomial α (witt_vector_ring p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : parameter_index_type α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → weighted_witt_fraction_bound p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + G) * s ≤ γ 2 → ∀ x : parameter_index_type α β μ → witt_vector_ring p,
      witt_polynomial_weight_condition p n 3 k' x (auxiliary_relation_polynomial den num e E mon) (distinguished_sum_index u) (capped_power a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def height_inequality_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F) (ν : ℝ),
  ∑ i, ht (z i) + 2 * logarithmic_field_height F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ lie_hom_of_commutator (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ lie_hom_of_commutator (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * logarithmic_field_height F)

def dominating_integral_linear_combination : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, lie_hom_of_commutator (y f) ≤ (Fintype.card φ + 2) * logarithmic_field_height F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def finite_place_common_denominator : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ lie_hom_of_commutator M ≤ 4 * logarithmic_field_height F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), lie_hom_of_commutator a ≤ ∑ f, ht (x f) + (Fintype.card φ + 5) * logarithmic_field_height F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def arithmetic_coordinate_condition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logarithmic_field_height F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lie_hom_of_commutator U ≤ N * J ∧ M ≠ 0 ∧
      lie_hom_of_commutator M ≤ N * logarithmic_field_height F ∧ lie_hom_of_commutator μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + place_selection_height β a b / finrank ℚ F ≤ log_residue_norm U + N * logarithmic_field_height F

def number_field_polynomial_condition_96 : Prop := number_field_extension_condition_5 → (∃ B, polynomial_height_bound_5 B) → relation_complexity_condition
def arithmetic_polynomial_of_field_independence : Prop := fractional_ideal_approximation_at_infinity → model_lifting_polynomial_condition
def field_bound_of_ideal_bound : Prop := integral_basis_linear_independence_condition → bounded_trace_dual_denominator
def number_field_polynomial_bound_82 : Prop := bounded_trace_dual_denominator → integral_basis_independence_condition → logarithmic_field_height_error_bound
def arithmetic_polynomial_system_1 : Prop := GrowthDualityHypotheses → number_field_polynomial_condition_177
def arithmetic_polynomial_presentation : Prop := number_field_extension_condition_5 → is_adapted_family.integer_log_size_infinite_place_laws → is_adapted_family.nested_polynomial_evaluation_bounds → relation_complexity_condition → number_field_polynomial_condition_177 →
  model_lifting_polynomial_condition → logarithmic_field_height_error_bound → ModelLiftingPrinciples
def arithmetic_coeff_condition : Prop := number_field_extension_condition_5 → is_adapted_family.homogeneous_relation_power_transfer → is_adapted_family.nested_polynomial_evaluation_bounds → ModelLiftingPrinciples → ideal_parameter_bound
def finite_family_of_ideal_estimate : Prop := integral_basis_linear_independence_condition → height_inequality_condition
def exists_archimedean_dominating_combination : Prop := fractional_ideal_approximation_at_infinity → dominating_integral_linear_combination
def finite_bound_of_ideal_bounds : Prop := fractional_ideal_approximation_at_infinity → integral_basis_linear_independence_condition → finite_place_common_denominator
def arithmetic_coordinates_of_witt_renaming : Prop := height_inequality_condition → dominating_integral_linear_combination → finite_place_common_denominator → arithmetic_coordinate_condition
def number_field_poly_system_condition : Prop := number_field_extension_condition_5 → is_adapted_family.integer_log_size_infinite_place_laws → ideal_parameter_bound → arithmetic_coordinate_condition → is_adapted_family.compatible_presentation_of_degree_one →
  is_adapted_family.witt_discriminant_condition → logarithmic_height_finite_place_condition → nat_predicate_condition (· = 1)

end w_arith.AllDegreesForm_1.height_bound_with_error

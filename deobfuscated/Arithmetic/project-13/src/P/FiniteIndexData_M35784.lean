import P.WeightedNormMulLe_M19410
import P.PlaceHeightPowMul_M46618
import P.IntermediateFieldPolynomialConditionHo_M17668
import P.EvalWeightedHomogeneousScale_M80816
import P.ProjectiveImageCriterion_M02031
import P.LogarithmicFieldHeight_M41448
import P.IndependentTriple_M69566

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial NumberField Module Height w_arith.V translated_modular_norm
open AbcStatement_1 (ht)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.V.ArithmeticReduction (AdmissiblePolynomialFamily framed_exponent_bounds_1)
open w_arith.V.has_negligible_height (Fra_100 eval_weighted_homogeneous_scale polynomial_congruence_mod_ideal ideal_elimination_condition Dominates_1)

def number_field_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + log_discriminant F

def placewise_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ lie_hom_of_commutator u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * logarithmic_field_height F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def intermediate_field_bound_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * logarithmic_field_height F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def FiniteIndexData : Prop := ∀ (X : FieldWithFinitelyGeneratedSubfield), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, der_108 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → number_field_bound B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ adelic_height (fun β => z.val (der_108 X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        bounded_field_coordinates e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : AbcStatement_1.Pair} (𝒰 : Fra_100 P)
end Descent

def number_field_extension_condition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F], number_field_bound 1 F = logarithmic_field_height F ∧
  ∀ B : ℕ, 1 ≤ number_field_bound B F ∧ recursive_complexity_bound B F = B * number_field_bound B F ∧ ∀ B', B ≤ B' → number_field_bound B F ≤
      number_field_bound B' F
def absolute_value_reduction : Prop := fractional_ideal_approximation_at_infinity → placewise_absolute_value_bound
def log_bound_of_ideal_estimate : Prop := integral_basis_linear_independence_condition → intermediate_field_bound_8

end w_arith.AllDegreesForm_1.height_bound_with_error

end

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open AbcStatement_1 (ht)
open w_arith.V.is_adapted_family (specialize weighted_witt_fraction_bound witt_homogeneous_certificate TwistedHolomorphicRepresentation)

structure IntegralCoordinateHeightBounds {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  local_log_height : number_field_bound B F ≤ ρ * J
  small : ∀ g, lie_hom_of_commutator (c g) ≤ ρ * J
  size : ∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ k
  det_den_ne_zero : eval_nested_mv_polynomial c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_nested_mv_polynomial c (z ∘ .inl) den * z (.inr l) = eval_nested_mv_polynomial c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ log_residue_norm M ≤ k * J

def ModelLiftingPrinciples : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralCoordinateHeightBounds den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * log_residue_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_ring p), k < p → IsUnit (s M) →
      sum_coordinate_data p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      weighted_witt_fraction_bound p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    TwistedHolomorphicRepresentation κ (r * J) fun i => z (.inl (e i))

def model_lifting_polynomial_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * logarithmic_field_height F ≤ X →
  ∃ a : 𝓞 F, lie_hom_of_commutator a ≤ X + 1 ∧ X - 1 ≤ log_residue_norm (1 + a * g)

def bounded_trace_dual_denominator : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ lie_hom_of_commutator δ ≤
    3 * logarithmic_field_height F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

abbrev parameter_index_type (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def auxiliary_relation_polynomial {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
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

def height_inequality_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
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
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), lie_hom_of_commutator a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * logarithmic_field_height F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def arithmetic_coordinate_condition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logarithmic_field_height F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lie_hom_of_commutator U ≤
          N * J ∧ M ≠ 0 ∧
      lie_hom_of_commutator M ≤ N * logarithmic_field_height F ∧ lie_hom_of_commutator μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + place_selection_height β a b / finrank ℚ F ≤ log_residue_norm U + N * logarithmic_field_height F

def arithmetic_polynomial_of_field_independence : Prop := fractional_ideal_approximation_at_infinity → model_lifting_polynomial_condition
def field_bound_of_ideal_bound : Prop := integral_basis_linear_independence_condition → bounded_trace_dual_denominator
def finite_family_of_ideal_estimate : Prop := integral_basis_linear_independence_condition → height_inequality_condition
def exists_archimedean_dominating_combination : Prop := fractional_ideal_approximation_at_infinity → dominating_integral_linear_combination
def finite_bound_of_ideal_bounds : Prop := fractional_ideal_approximation_at_infinity → integral_basis_linear_independence_condition → finite_place_common_denominator

end w_arith.AllDegreesForm_1.height_bound_with_error

end

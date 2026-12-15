import P.IntegralLieBracketBasis_M19799
import P.ExistsBoundedAnnihilatorOfAeval_M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis polynomial_ideal_point_set_condition Eqv exists_positive_trace_ratio)
open Lie (ProductFieldAutomorphism exists_integral_commutator_expansion)
variable {n l : ℕ} (H : WeightedLieBasis n l) {R : Type} [CommRing R]
variable (Λ : IntegralLieBracketBasis l) (A : Subring R)
def uniform_presentation_condition_1 (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (P : ∀ {n l : ℕ}, WeightedLieBasis n l → ℕ → IntegralLieBracketBasis l → Prop) : Prop := ∀ n l (H : WeightedLieBasis n l), Std H → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds H).eve_100 (Sₜ)))) h_arg_2719 PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem uniform_presentation_condition_1.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {P} (h_arg_10291 : uniform_presentation_condition_1 (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) P) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : uniform_presentation_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) P := @fun x0 x1 deformed_anticommutator cubic_parameter_bound => (@h_arg_10291 x0 x1 deformed_anticommutator cubic_parameter_bound).lift h_loc_15278
def root_element_product_factorization : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), AffineRelationSystem c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, ProductFieldAutomorphism H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.exists_uniform_valuation_bound_of_is_algebraic ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.exists_uniform_valuation_bound_of_is_algebraic ν u * x H i (a * u⁻¹.1))
def valuative_ideal_condition : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c _ => ∃ 𝒟 : Finset (transform_compatible _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], AffineRelationSystem c (⊤ : Subring R) → ∀ g : transform_compatible _ R,
    ProductFieldAutomorphism H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def integral_membership_and_utk_decomposition : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AffineRelationSystem c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def valuation_ideal_condition_1 : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, is_valuation_uniformizer O ϖ → AffineRelationSystem c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * k'
def torus_translate_denominator_bound : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AffineRelationSystem c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def twisted_matrix_intertwining_condition : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  AffineRelationSystem c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), coordinate_integrality_condition_1 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), coordinate_integrality_condition_1 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : complex_coordinate_condition _ O, LocalProjectiveCoordinates H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), coordinate_integrality_condition_1 I k 1 ∧ LocalProjectiveCoordinates H (k *ᵥ y)
def semisimple_coordinates_and_torus_conjugacy : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], AffineRelationSystem c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ bounded_lattice_pairs_of_mem H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : complex_coordinate_condition _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), LocalProjectiveCoordinates H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def ideal_valuation_condition_3 : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : transform_compatible _ O), 2 ≤ q →
  AffineRelationSystem c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → ProductFieldAutomorphism H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def ideal_valuation_condition_11 : Prop := uniform_presentation_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), AffineRelationSystem c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.exists_uniform_valuation_bound_of_is_algebraic ν ζ * k.map τ
end finite_scale_index.growth_subalgebra

module
public import P.NumberFieldPrimeCondition_M78240
public import P.TowerConstants_M84017
public import P.NumberFieldPolynomialHypothesis_M09399

@[expose] public section

noncomputable section
namespace w_arith.V.Torsion_1
open NumberField Module AbcStatement_1 Filter Polynomial w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.Moc_101

def compatible_coordinates {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def complex_element_condition (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure IntegralConjugateFamily {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : compatible_coordinates π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (compatible_coordinates π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : complex_element_condition m (z 0)

structure MinimalCoordinateBounds {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, IntegralConjugateFamily m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def complex_tuple_growth_condition {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def intermediate_field_condition_74 : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ complex_tuple_growth_condition ρ e J t

def derivative_continuity_condition : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def intermediate_field_bound_29 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def derivation_vectors_linear_independent : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : Tow_100 K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def finite_place_eval_integrality_criterion : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  complex_element_condition m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def intermediate_field_growth : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → rational_prime_weight_bound E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → complex_element_condition m (τ x) →
      (weighted_moment_condition N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (weighted_moment_condition N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def intermediate_field_condition : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (MinimalCoordinateBounds π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → rational_prime_weight_bound E (δ * J / 8) f μ →
    (∀ r j, compatible_coordinates π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (weighted_moment_condition N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (weighted_moment_condition N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        weighted_moment_condition N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure SmoothPresentationTower {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : SmoothHomogeneousPresentation
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : NumberFieldLimitModel 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, MinimalCoordinateBounds π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  eventually_polynomial_relation : ∀ e, ∀ᶠ i in 𝒮.U, complex_tuple_growth_condition ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] SmoothPresentationTower.field SmoothPresentationTower.numberField

def rational_pair_value_property : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : SmoothPresentationTower k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.has_negligible_height (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def binary_polynomial_cover_property : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (SmoothPresentationTower k π δ c ρ)

def intermediate_field_estimate_5 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), MinimalCoordinateBounds π δ c J m z → ¬ complex_tuple_growth_condition ρ e J fun j => z (some j) 0

def intermediate_field_degree_condition_31 : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, IntegralConjugateFamily m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def embedding_condition_of_discr_prime_support : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → complex_element_condition m (σ x)

def bounded_conjugate_generating_family : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, complex_element_condition m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, IntegralConjugateFamily m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def number_field_extension_condition_83 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → directional_derivative_nonneg_criterion.arithmetic_field_extension_condition → derivation_vectors_linear_independent
def intermediate_field_degree_bound_4 : Prop := tower_local_absolute_value_condition → finite_place_eval_integrality_criterion → intermediate_field_growth
def multivariate_lattice_hypothesis : Prop := derivative_continuity_condition → intermediate_field_growth → intermediate_field_condition
def lattice_estimate_condition : Prop := directional_derivative_nonneg_criterion.ded_100 → rational_pair_value_property
def integer_lattice_condition : Prop := directional_derivative_nonneg_criterion.ded_100 → directional_derivative_nonneg_criterion.intermediate_field_condition_76 → exists_integral_embedding_over_ultrafilter → number_field_polynomial_log_estimate → log_derivative_weighted_moments →
  number_field_polynomial_log_condition → intermediate_field_bound_29 → derivation_vectors_linear_independent → rational_pair_value_property → intermediate_field_condition → binary_polynomial_cover_property
def intermediate_field_height_bound_2 : Prop := subfield_degree_condition → binary_polynomial_cover_property → intermediate_field_estimate_5
def intermediate_field_embedding_condition : Prop := derivative_continuity_condition → intermediate_field_condition_74 → intermediate_field_estimate_5 → intermediate_field_degree_condition_31
def number_field_descent_condition_25 : Prop := number_field_polynomial_hypothesis_7 → bounded_conjugate_generating_family
def field_counting_reduction : Prop := embedding_condition_of_discr_prime_support → bounded_conjugate_generating_family → intermediate_field_degree_condition_31 → CountingFields_1.number_field_prime_condition_65

theorem valuation_condition_of_duality_and_expansion (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) (expansion : directional_derivative_nonneg_criterion.arithmetic_field_extension_condition) (values : directional_derivative_nonneg_criterion.ded_100)
    (points : directional_derivative_nonneg_criterion.intermediate_field_condition_76) (base_scheme : subfield_degree_condition) (is_algebraic_of_is_integral_adjoin : exists_integral_embedding_over_ultrafilter) (tower_1 : number_field_polynomial_log_estimate)
    (exists_valuation_unit_family : log_derivative_weighted_moments) (pole : number_field_polynomial_log_condition) (exists_finsupp_finite_place_exponents : tower_local_absolute_value_condition) (theta : number_field_polynomial_hypothesis_7)
    (choice : intermediate_field_condition_74) (derivative_continuity : derivative_continuity_condition) (derivative : intermediate_field_bound_29) (radical : finite_place_eval_integrality_criterion)
    (discriminant : embedding_condition_of_discr_prime_support) (rank : number_field_extension_condition_83) (affine_combination_derivation : intermediate_field_degree_bound_4)
    (h_arg_7942 : multivariate_lattice_hypothesis) (negligible_height_of_weight_bound : lattice_estimate_condition) (sequence : integer_lattice_condition) (relation : intermediate_field_height_bound_2)
    (count : intermediate_field_embedding_condition) (generated : number_field_descent_condition_25) (core : field_counting_reduction) : CountingFields_1.number_field_prime_condition_65 :=
  core discriminant (generated theta) (count derivative_continuity choice (relation base_scheme (sequence values points is_algebraic_of_is_integral_adjoin tower_1
    exists_valuation_unit_family pole derivative (rank dual expansion) (negligible_height_of_weight_bound values) (h_arg_7942 derivative_continuity (affine_combination_derivation exists_finsupp_finite_place_exponents radical)))))

end w_arith.V.Torsion_1

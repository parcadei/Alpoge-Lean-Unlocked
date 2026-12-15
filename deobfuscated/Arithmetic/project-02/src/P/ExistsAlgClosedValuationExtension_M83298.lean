module
public import P.UniformBoxBounds_M87300
public import P.EtaleSolutionOfCoarsening_M30813

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion

def exists_complementary_rank_minor {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.parametrization_support_condition i w f then 𝒮.𝔸.val i (m f a) else 0

def exists_alg_closed_valuation_extension (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def derivation_coordinates {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def IndependentTriple {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def derivation_height {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w))

def bound (𝒮 : SmoothHomogeneousPresentation) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def derivation_system_bound {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k) ∧ rational_place_norm w (c k) ≤ bound 𝒮 μ i w) ∧ der_108 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.derivation_eval_quotient v (f k) a)

def polynomial_system_elimination_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.PrimePowerFiberScaling Φ → X.SeparatedBasisData v → ∀ ε > (0 : ℝ), derivation_system_bound X Φ v μ ∨ X.derivation_bound_condition Φ v (μ + ε)

def derivation_family_rank_reduction : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.PrimePowerFiberScaling Φ → X.rational_derivation_family_condition v → derivation_system_bound X Φ v μ →
    ∃ (X' : MonicPolynomialSystem 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.PrimePowerFiberScaling Φ' ∧ X'.rational_derivation_family_condition v' ∧ X.exists_large_parameter_threshold Φ v + min μ (r * μ) ≤ X'.exists_large_parameter_threshold Φ' v'

def AbsoluteValueExtensionLaws : Prop := (∀ w x, exists_alg_closed_valuation_extension w x = rational_place_norm w x) ∧ (∀ q, IsNonarchimedean (exists_alg_closed_valuation_extension (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (rational_place_norm w x)).Finite ∧ ∑ᶠ w, Real.log (rational_place_norm w x) = 0 ∧
    ∑ᶠ w, |Real.log (rational_place_norm w x)| ≤ 2 * ht x

def normalized_derivation_height_limit : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.PrimePowerFiberScaling Φ → IndependentTriple X u → X.SeparatedBasisData v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X u) i w)) ∧
      (Function.support fun w => Real.log (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X u) i w))).Finite) ∧
    Tendsto (fun i => derivation_height X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v)))

def prime_abs_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      rational_place_norm w (𝒮.𝔸.val i y) * a i w ≤ etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure DerivationExtensionCriterion {𝒮 : SmoothHomogeneousPresentation} (X X' : MonicPolynomialSystem 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def arithmetic_polynomial_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : MonicPolynomialSystem 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def span_base_change : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X X' : MonicPolynomialSystem 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.SeparatedBasisData v → ∃ W, DerivationExtensionCriterion X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.rational_derivation_family_condition v → derivation_subspace_condition W)

def absolute_value_poly_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X X' : MonicPolynomialSystem 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.PrimePowerFiberScaling Φ → X'.PrimePowerFiberScaling Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.SeparatedBasisData v → X'.SeparatedBasisData v' → DerivationExtensionCriterion X X' j v (Submodule.span X'.K (Set.range v')) →
    X.exists_large_parameter_threshold Φ v ≤ X'.exists_large_parameter_threshold Φ' v'

def chart_density_inequality_of_place_bounds : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.PrimePowerFiberScaling Φ → IndependentTriple X b → X.SeparatedBasisData v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → derivation_subspace_condition (Submodule.span X.K (Set.range b)) →
  (∀ x, reflected_polynomial_derivation_bound f₀ g₀ (b (.inl x)) = 0) → reflected_polynomial_derivation_bound f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, reflected_polynomial_derivation_bound p.1 p.2 (b x) = reflected_polynomial_derivation_bound f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.parametrization_support_condition i w (p.1 k) ∧
    rational_place_norm w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.compact_chart_density_gluing Φ (X.derivation_eval_quotient fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v)

def absolute_value_independence_condition_1 : Prop := ded_100 → AbsoluteValueExtensionLaws → arithmetic_field_extension_condition → normalized_derivation_height_limit
def prime_abs_of_extension_laws : Prop := ded_100 → AbsoluteValueExtensionLaws → prime_abs_condition
def section_frame_number_field_adjoin_condition : Prop := chart_number_field_extension_condition → arithmetic_polynomial_condition
def is_prime_absolute_value : Prop := number_field_arithmetic_condition_7 → arithmetic_field_extension_condition → span_base_change
def absolute_value_poly_condition_of_lift : Prop := ded_100 → chart_number_field_extension_condition → arithmetic_field_extension_condition → span_base_change → normalized_derivation_height_limit → prime_abs_condition →
  absolute_independence_property → absolute_value_poly_condition
def prime_abs_value_condition_2 : Prop := ded_100 → AbsoluteValueExtensionLaws → normalized_derivation_height_limit → prime_abs_condition → absolute_independence_condition → absolute_independence_hypothesis →
  absolute_value_independence_condition → chart_density_inequality_of_place_bounds
def local_prime_absolute_condition : Prop := absolute_value_poly_condition → field_tower_condition_4
def prime_absolute_value_condition_15 : Prop := ded_100 → UniformBoxBounds → AbsoluteValueExtensionLaws → normalized_derivation_height_limit → small_dual_vector_or_bounded_matrix → polynomial_system_elimination_condition
def arithmetic_polynomial_of_padic_section : Prop := ded_100 → arithmetic_polynomial_condition → span_base_change → absolute_value_linear_condition → absolute_value_poly_condition →
  chart_density_inequality_of_place_bounds → derivation_family_rank_reduction
def absolute_value_linear_bound : Prop :=
  chart_number_field_extension_condition → polynomial_system_elimination_condition → field_tower_condition_4 → derivation_family_rank_reduction → number_field_extension_condition_15 → chart_gluing_field_extension_condition → admissible_degree_predicate

theorem transfer_of_polynomial_solution (values : ded_100) (eventually_uniform_galois_estimate : UniformBoxBounds) (expansion : arithmetic_field_extension_condition) (dual : number_field_arithmetic_condition_7)
    (analytic_family_specialization_1 : chart_number_field_extension_condition) (complex_matrix_reduction_consequences : number_field_extension_condition_15) (space : chart_gluing_field_extension_condition) (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (pivot : determinant_product_lower_bounds)
    (absolute_value_extension_estimate : polynomial_solution_condition_1) (transfer : bounded_independent_integer_vectors) (lattice : exists_simultaneous_padic_basis_change) (short : valued_independence_condition_1)
    (bracket : absolute_value_independence_condition) (presentation_relation : valued_independence_hypothesis) (limit : absolute_value_independence_condition_1) (sum : prime_abs_of_extension_laws)
    (adjoin : section_frame_number_field_adjoin_condition) (finite_submodule_data : is_prime_absolute_value) (exists_large_parameter_threshold : absolute_value_poly_condition_of_lift) (local_exponent_sum_sub_correction : prime_abs_value_condition_2)
    (mono : local_prime_absolute_condition) (dichotomy : prime_absolute_value_condition_15) (step : arithmetic_polynomial_of_padic_section) (free : absolute_value_linear_bound) : admissible_degree_predicate :=
  let prime_absolute_value_condition_5 := limit values exists_finsupp_finite_place_exponents expansion
  let scaled_span_pow_mul_mem := exists_large_parameter_threshold values analytic_family_specialization_1 expansion (finite_submodule_data dual expansion) prime_absolute_value_condition_5 (sum values exists_finsupp_finite_place_exponents) (absolute_value_extension_estimate pivot).2.2
  free analytic_family_specialization_1 (dichotomy values eventually_uniform_galois_estimate exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 (short transfer lattice)) (mono scaled_span_pow_mul_mem)
    (step values (adjoin analytic_family_specialization_1) (finite_submodule_data dual expansion) (presentation_relation bracket) scaled_span_pow_mul_mem
      (local_exponent_sum_sub_correction values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 (sum values exists_finsupp_finite_place_exponents) (absolute_value_extension_estimate pivot).1 (absolute_value_extension_estimate pivot).2.1 bracket)) complex_matrix_reduction_consequences space

end w_arith.V.weighted_order_bound.is_surjective_mod_prime

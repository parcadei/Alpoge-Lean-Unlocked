import P.ValuationPowDegreeLeOfTotalDegreeLe_M85510

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
def extended_equations {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
def exists_countable_compatible_extension (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : NormalizedMomentBounds p n ι →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] NormalizedMomentBounds p n (Ext ι Φ Ψ) :=
  ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) fun l => exists_universal_support_polynomial p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l)

def exists_bounded_nonzero_multiplier : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, ring_element_condition_1 n (Δ * x)) ∧ 4 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ number_field_bound_1 n F ∧ 40 ≤ number_field_bound_1 n F
def prime_set_weight_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : SeparatingFormFamily F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 → 4 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, lie_hom_of_commutator (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ log_residue_norm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤
      finrank ℚ F * log_residue_norm (∑ f, y f * aeval c.z (c.Λ f))
def prime_set_norm_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : SeparatingFormFamily F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ lie_hom_of_commutator M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ lie_hom_of_commutator U ≤ log_residue_norm Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * log_residue_norm Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - valuation_pow_degree_le_of_total_degree_le v (aeval c.z (c.Λ (c.fin v)))) * paired_integrals_eq_diagonal v ≤
      finrank ℚ F * log_residue_norm U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ lie_hom_of_commutator (B f) ≤ lie_hom_of_commutator U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def is_unramified_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, lie_hom_of_commutator ((N : 𝓞 F) + m * u) ≤ lie_hom_of_commutator u + Fintype.card Φ * b + Real.log (3 * degree_exponential_bound F) ∧
    ∀ f, lie_hom_of_commutator (((N : 𝓞 F) + m * u) * y f) ≤ lie_hom_of_commutator u + Fintype.card Φ * b + Real.log (3 * degree_exponential_bound F)
structure InvariantIntegralParameters {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c : SeparatingFormFamily F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, ring_element_condition_1 n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ number_field_bound_1 n F ∧ 40 ≤ c.θ ∧ lie_hom_of_commutator M ≤ c.θ ∧ lie_hom_of_commutator U ≤ 14 * k ^ 3 * c.θ ∧
    log_residue_norm (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, lie_hom_of_commutator (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ log_residue_norm U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x =
    A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ lie_hom_of_commutator (B f) ≤ lie_hom_of_commutator U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def nonempty_invariant_integral_parameters : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : SeparatingFormFamily F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (InvariantIntegralParameters c)
def exists_scaled_solution_extended_equations : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : SeparatingFormFamily F n k ι κ Φ Ψ) (H : InvariantIntegralParameters c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k → 2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, ring_element_condition_1 n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ lie_hom_of_commutator (Y l) - e l * Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (extended_equations c.ρ c.Λ c.μ c.use j) = 0
def witt_span_polynomial_reduction : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : NormalizedMomentBounds p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t → (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ weight_filtration_1 p _ _ 1 k → (∀ f, weighted_moment_condition p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) →
  ∃ R : Φ → Ψ → NormalizedMomentBounds p n ι,
    padic_polynomial_hom p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, padic_polynomial_hom p n (X (.inr (.inr (.inr (f, ψ, false))))) * exists_countable_compatible_extension p n (R f ψ) ∈
      weighted_poly_filtration p n k' (fun i => map (Int.castRingHom (witt_vector_ring p)) (extended_equations ρ Λ μ use i)) (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
    ∀ f, padic_polynomial_hom p n (Λ f) * P - ∑ ψ ∈ use f, padic_polynomial_hom p n (μ f ψ) * R f ψ ∈ witt_coordinate_span_1 p n k ρ
def compatible_extension_ideal_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι → witt_vector_ring p), 0 < n →
  (∀ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z (padic_polynomial_hom p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ witt_coordinate_span_1 p n k ρ, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → witt_vector_ring p) (P : NormalizedMomentBounds p n ι), ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ => n) z' (exists_countable_compatible_extension p n P) =
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => z' (.inl l)) P

def prime_set_extension_condition : Prop := dedekind_specialization_condition_2 → integral_basis_linear_independence_condition → exists_bounded_nonzero_multiplier
def dedekind_integer_condition : Prop := fractional_ideal_approximation_at_infinity → prime_set_weight_bound
def ideal_field_finiteness : Prop := integral_basis_linear_independence_condition → integral_basis_independence_condition → prime_set_norm_bound
def prime_set_support_condition : Prop := fractional_ideal_approximation_at_infinity → is_unramified_extension
def prime_set_enlargement_condition : Prop := exists_bounded_nonzero_multiplier → prime_set_weight_bound → prime_set_norm_bound → nonempty_invariant_integral_parameters
def compatible_extension_domain_condition : Prop := dedekind_ideal_condition_4 → is_unramified_extension → exists_scaled_solution_extended_equations
def ideal_index_criterion : Prop := nonempty_invariant_integral_parameters → exists_scaled_solution_extended_equations → witt_span_polynomial_reduction → compatible_extension_ideal_condition → nat_predicate_condition

end w_arith.Flat

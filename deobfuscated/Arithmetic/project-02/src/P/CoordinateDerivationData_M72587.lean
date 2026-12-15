import P.ExistsCountableCompatibleExtension_M08416

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def SeparatingFormFamily.CoordinateDerivationData {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : SeparatingFormFamily F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * number_field_bound_1 n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
def polynomial_growth_condition_53 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : SeparatingFormFamily F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.CoordinateDerivationData x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) (rename x h) ∈ Submodule.span (padic_matrix_set_transform p) {P | c.invariant_moment_condition p P} * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
def number_field_polynomial_condition_43 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → polynomial_bound_condition_7 E n (7 * a) B →
  polynomial_growth_condition_53 E n a (sequence_bound_3 B)

def number_field_polynomial_condition_99 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 → lie_hom_of_commutator a ≤ θ → lie_hom_of_commutator b ≤ θ →
  32 * (lie_hom_of_commutator Δ + Real.log (3 * degree_exponential_bound F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * lie_hom_of_commutator M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      lie_hom_of_commutator s ≤ Real.log N - θ / 2 ∧ lie_hom_of_commutator t ≤ Real.log N - θ / 2
def has_nondegenerate_form : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (padic_matrix_set_transform p) (fun _ : ι => n) fun l => exists_universal_support_polynomial p (fun _ : ι' => n) (padic_matrix_set_transform p) (f l)
  (∀ P ∈ witt_coordinate_span_1 p n k ρ, φ P ∈ witt_coordinate_span_1 p n k ρ') ∧ (∀ x, φ (padic_polynomial_hom p n x) = padic_polynomial_hom p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ weight_filtration_1 p (fun _ : ι => n) (padic_matrix_set_transform p) 1 D, φ P ∈ weight_filtration_1 p (fun _ : ι' => n) (padic_matrix_set_transform p) 1 D) ∧
  ∀ P ∈ weighted_poly_filtration p n k (fun i => map (Int.castRingHom (witt_vector_ring p)) (ρ i)) (fun _ => u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ weighted_poly_filtration p n k (fun i => map (Int.castRingHom (witt_vector_ring p)) (ρ' i)) u' e τ' γ 1
def number_field_multivariate_polynomial_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) → u 1 = x 2 → e 1 = G →
  padic_polynomial_hom p n Ω ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k₁ ⊓ weight_filtration_1 p _ (padic_matrix_set_transform p) τ W → W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  padic_polynomial_hom p n Ω * disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) (rename ![x 0, x 1] h) ∈
    (associated_submodule_2 p (padic_matrix_set_transform p) n k' (fun i => symbol p n (ρ i)) ⊔
      weighted_poly_filtration p n k' (fun i => map (Int.castRingHom (witt_vector_ring p)) (ρ i)) u e τ γ 1) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k₁ →
  padic_polynomial_hom p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ weighted_poly_filtration p n k' (fun i => map (Int.castRingHom (witt_vector_ring p)) (ρ i)) u e τ γ 2

abbrev combined_index_type (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
def universal_coordinate_substitution {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (combined_index_type ι Φ Ψ) ℤ
  | .inl i => rename .inl (extended_equations ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (combined_index_type ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

def mv_polynomial_system_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : SeparatingFormFamily F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ → combined_index_type ι Φ Ψ) (e : ℕ → ℕ) (τ : combined_index_type ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 = .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) (rename x h) ∈ Submodule.span (padic_matrix_set_transform p) {P | c.invariant_moment_condition p P} * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k →
  padic_polynomial_hom p n (omega c.Λ) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (2 * k + 2 : ℕ) ⊓ weight_filtration_1 p _ (padic_matrix_set_transform p) τ ((W + 1) * t) ∧
    padic_polynomial_hom p n (omega c.Λ) * disjoint_average_norm_dist_bounds p (fun _ : combined_index_type ι Φ Ψ => n) (padic_matrix_set_transform p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (associated_submodule_2 p (padic_matrix_set_transform p) n k' (fun i => symbol p n (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j i)) ⊔ weighted_poly_filtration p n k'
        (fun i => map (Int.castRingHom (witt_vector_ring p)) (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (2 * k + 2 : ℕ)

def polynomial_height_condition_48 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : SeparatingFormFamily F n k ι κ Φ Ψ) (H : InvariantIntegralParameters c) (x : Fin 2 → ι), 0 < n → 3 ≤ k → Fintype.card Φ ≤ k → c.CoordinateDerivationData x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * log_residue_norm a ∧ lie_hom_of_commutator a ≤ 2 * c.θ ∧
    lie_hom_of_commutator M ≤ c.θ ∧ lie_hom_of_commutator β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : combined_index_type ι Φ Ψ → 𝓞 F) (e : combined_index_type ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧ e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, ring_element_condition_1 n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        lie_hom_of_commutator (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (universal_coordinate_substitution c.ρ c.Λ c.μ c.use x j r) = 0

def polynomial_size_condition_3 : Prop := has_nondegenerate_form → mv_polynomial_system_condition_1
def mv_polynomial_relation_condition_3 : Prop := dedekind_ideal_condition_4 → exists_scaled_solution_extended_equations → is_unramified_extension → number_field_polynomial_condition_99 → polynomial_height_condition_48
def polynomial_solution_condition : Prop := integral_basis_linear_independence_condition → integral_basis_independence_condition → number_field_polynomial_condition_99
def coefficient_height_bound_3 : Prop := nonempty_invariant_integral_parameters → compatible_extension_ideal_condition → polynomial_height_condition_48 → mv_polynomial_system_condition_1 → number_field_multivariate_polynomial_condition_1 → number_field_polynomial_condition_43

end w_arith.Flat

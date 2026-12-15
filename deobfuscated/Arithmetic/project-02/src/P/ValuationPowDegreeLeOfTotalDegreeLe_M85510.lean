import P.PolynomialBoundCondition_M45695

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

section NormalizedMomentBounds
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev NormalizedMomentBounds (ι : Type) : Type := Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (NormalizedMomentBounds p n ι) :=
  eval₂ (Int.castRingHom _) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) f
def padic_polynomial_hom (f : MvPolynomial ι ℤ) : NormalizedMomentBounds p n ι := disjoint_average_norm_dist_bounds p _ _ (map (Int.castRingHom (PrimeLocalAnalysis.padic_matrix_set_transform p)) f)
def witt_coordinate_span_1 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (NormalizedMomentBounds p n ι) :=
  associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (fun i => symbol p n (ρ i)) * weight_filtration_1 p _ _ 1 k
def weighted_moment_condition (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : NormalizedMomentBounds p n ι) : Prop :=
  padic_polynomial_hom p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {padic_polynomial_hom p n (μ ψ)} *
    (weight_filtration_1 p _ _ 1 k ⊓ weight_filtration_1 p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ witt_coordinate_span_1 p n k ρ
end NormalizedMomentBounds

def valuation_pow_degree_le_of_total_degree_le {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def paired_integrals_eq_diagonal {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def IsForm_1 {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure SeparatingFormFamily (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : number_field_bound_1 n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ ring_element_condition_1 n (z l) ∧ lie_hom_of_commutator (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, IsForm_1 k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, IsForm_1 k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ lie_hom_of_commutator (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, IsForm_1 k w (μ f ψ) (mu f ψ) ∧ lie_hom_of_commutator (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * paired_integrals_eq_diagonal v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  field_tower_derivation_property_of_uniformity : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - valuation_pow_degree_le_of_total_degree_le v (aeval z (Λ (fin v)))) * paired_integrals_eq_diagonal v + ∑ v : InfinitePlace F, v.mult * V v

def SeparatingFormFamily.invariant_moment_condition {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : SeparatingFormFamily F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : NormalizedMomentBounds p n ι) : Prop :=
  P ∈ weight_filtration_1 p _ _ 1 k ∧ ∀ f, weighted_moment_condition p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def arithmetic_index_bound (k : ℕ) : ℕ := 1000 * k ^ 4
def sequence_bound_3 (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * arithmetic_index_bound k * (B (arithmetic_index_bound k) + 1)) ^ 2

def degree_sequence_bound (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : SeparatingFormFamily F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → log_residue_norm M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_ring p) (u : witt_vector_ring p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.invariant_moment_condition p P → ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def nat_predicate_condition : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → polynomial_bound_condition_7 E n (5 * a ^ 2) B →
  degree_sequence_bound E n a (sequence_bound_3 B)

end w_arith.Flat

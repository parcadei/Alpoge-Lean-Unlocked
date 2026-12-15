module
public import P.IndependentTriple_M16869

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

def ideal_norm_factorization_bound_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def number_ring_ideal_condition : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def has_bounded_ideal_norm : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def has_ideal_factorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      derivation_finset_prod (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def exists_denominator_ideal_with_norm_bound : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def number_field_ideal_condition_20 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * number_field_log_bound F

def arithmetic_ideal_condition_6 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), number_field_log_bound F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ lie_hom_of_commutator n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * number_field_log_bound F

def ideal_norm_condition_15 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → number_field_log_bound F ≤ H → lie_hom_of_commutator L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ lie_hom_of_commutator U ≤ K * H ∧ lie_hom_of_commutator M ≤ K * number_field_log_bound F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      derivation_finset_prod (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        derivation_finset_prod (Algebra.norm ℤ U) + K * number_field_log_bound F

def ideal_factor_condition_1 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → number_field_log_bound F ≤ H → lie_hom_of_commutator L₀ ≤ H →
    (∀ f, lie_hom_of_commutator (L f) ≤ H) → lie_hom_of_commutator x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, lie_hom_of_commutator (g f) ≤ K * H) ∧ lie_hom_of_commutator μ ≤ K * H

def ideal_transfer_condition_1 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), number_field_log_bound F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ lie_hom_of_commutator (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ lie_hom_of_commutator (w f i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * number_field_log_bound F

def ideal_norm_bound_1 : Prop := bounded_common_denominator → exists_denominator_ideal_with_norm_bound
def number_field_ideal_class_condition : Prop := witt_variable_renaming_condition → exists_denominator_ideal_with_norm_bound → number_field_ideal_condition_20
def number_field_ideal_factorization_condition_1 : Prop := integer_log_size_infinite_place_laws → witt_variable_renaming_condition → exists_denominator_ideal_with_norm_bound → has_ideal_factorization → arithmetic_ideal_condition_6
def number_field_ideal_condition_29 : Prop := integer_log_size_infinite_place_laws → witt_variable_renaming_condition → ideal_norm_condition_15
def number_field_ideal_divisibility_condition : Prop := integer_log_size_infinite_place_laws → number_field_polynomial_condition_49 → ideal_factor_condition_1
def number_field_ideal_norm_condition : Prop := integer_log_size_infinite_place_laws → witt_variable_renaming_condition → number_ring_ideal_condition → number_field_ideal_condition_20 → ideal_transfer_condition_1
def ideal_factorization_condition_3 : Prop := integer_log_size_infinite_place_laws → bounded_common_denominator → number_ring_ideal_condition → ideal_norm_factorization_bound_condition → has_bounded_ideal_norm →
  arithmetic_ideal_condition_6 → ideal_norm_condition_15 → ideal_factor_condition_1 → ideal_transfer_condition_1 → arithmetic_coordinate_condition

theorem ideal_bound_of_norm_and_factorization (product : ideal_norm_factorization_bound_condition) (absNorm : has_bounded_ideal_norm) (rational_parameter_subspace : has_ideal_factorization)
    (eventually_uniform_galois_estimate : number_ring_ideal_condition) (ideal : ideal_norm_bound_1) (sized : number_field_ideal_class_condition)
    (coprime : number_field_ideal_factorization_condition_1) (quotient : number_field_ideal_condition_29) (reduce : number_field_ideal_divisibility_condition)
    (infinite : number_field_ideal_norm_condition) (parts : ideal_factorization_condition_3) : arithmetic_coordinates_of_witt_renaming := fun exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds residue denominator =>
  parts exists_bihomogeneous_coordinates denominator eventually_uniform_galois_estimate product absNorm (coprime exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds (ideal denominator) rational_parameter_subspace)
    (quotient exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds) (reduce exists_bihomogeneous_coordinates residue)
    (infinite exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds eventually_uniform_galois_estimate (sized witt_variable_renaming_of_polynomial_bounds (ideal denominator)))

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition

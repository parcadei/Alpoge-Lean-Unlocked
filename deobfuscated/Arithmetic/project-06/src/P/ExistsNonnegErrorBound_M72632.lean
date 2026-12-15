import P.ExistsPolynomialGlCurveOfNilpotent_M36243

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

def exists_nonneg_error_bound (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)

def arithmetic_polynomial_condition_79 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (u : F)

def polynomial_product_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ augmented_variable_weight_1 (s := s) n k τ u l ∧ augmented_variable_weight_1 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ trace_projected_ad_mul_ad k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ indexed_integral_expression s z u M ∧ log_residue_norm (z (u j)) ≤ diagonal_homeomorph k * J / 4 ∧
    0 ≤ transform_filtered_polynomial k γ j ∧ transform_filtered_polynomial k γ j + 1 / (trace_projected_ad_mul_ad k : ℝ) ≤ g j * (log_residue_norm (z (u j)) / (diagonal_homeomorph k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  indexed_integral_expression s z u M ≠ 0 ∧ log_residue_norm (indexed_integral_expression s z u M) ≤ trace_projected_ad_mul_ad k * (diagonal_homeomorph k * J)

def number_field_polynomial_condition_34 : Prop := dedekind_factorial_bound_context_condition → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    recursive_complexity_bound ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (z (u j) : F)) →
  (∀ l : augmented_variable_index ι Unit s, augmented_exponents n k q J τ z u l * Real.log q ≤ augmented_variable_weight_1 n k τ u l * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates n k q J z u c l) - augmented_exponents n k q J τ z u l * Real.log q) ≤ diagonal_homeomorph k * J) ∧
  (trace_projected_ad_mul_ad k : ℝ) * (Q' + 1) * Real.log q ≤ diagonal_homeomorph k * J

def lattice_period_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ integral_transform_congruence → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, integral_polynomial_height_condition k integral_transform_congruence J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : base_or_paired_fiber_index κ Unit s, integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) ∧
    aeval (fun l => (augmented_coordinates n k q J z u c l : F) / (q : F) ^ augmented_exponents n k q J τ z u l) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, augmented_coordinates n k q J z u c (block_coordinate_index_1 (ι := ι) s j) = z (u j)

def exponent_encoding_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : base_or_paired_fiber_index κ Unit s, MvPolynomial.map σ (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) =
      relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ weighted_polynomial_index n k τ ρ i) ∧
    weighted_polynomial_index n k τ ρ i ≤ (n + 1) * k ^ 3

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

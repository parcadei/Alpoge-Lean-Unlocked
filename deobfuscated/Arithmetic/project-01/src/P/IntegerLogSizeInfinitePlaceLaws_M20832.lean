import P.ExistsNonnegErrorBound_M72632

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

def integer_log_size_infinite_place_laws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ lie_hom_of_commutator x ∧ log_residue_norm (x * y) ≤ log_residue_norm x + log_residue_norm y

def number_field_polynomial_hypothesis_1 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (packing_parameter_bound_1 n k : ℝ) * τ l ≤ exists_integral_lift_of_integer n k τ l ∧ exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : augmented_variable_index ι Unit s, 0 ≤ augmented_variable_weight_1 (s := s) n k τ u l ∧ augmented_variable_weight_1 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () 1) = exists_integral_lift_of_integer n k τ (u j) * level_operator_weight n k

def filtration_condition_2 : Prop := integer_log_size_infinite_place_laws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (log_residue_norm (z (u j)) / J)) →
    M ≠ 0 → log_residue_norm M ≤ k * J →
  (∀ j < s, g j ≤ trace_projected_ad_mul_ad k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ indexed_integral_expression s z u M ∧ log_residue_norm (z (u j)) ≤ diagonal_homeomorph k * J / 4 ∧
    0 ≤ transform_filtered_polynomial k γ j ∧ transform_filtered_polynomial k γ j + 1 / (trace_projected_ad_mul_ad k : ℝ) ≤ g j * (log_residue_norm (z (u j)) / (diagonal_homeomorph k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  indexed_integral_expression s z u M ≠ 0 ∧ log_residue_norm (indexed_integral_expression s z u M) ≤ trace_projected_ad_mul_ad k * (diagonal_homeomorph k * J)

def prime_log_bounds_of_vojta : Prop := dedekind_factorial_bound_context_condition → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  recursive_complexity_bound ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (trace_projected_ad_mul_ad k : ℝ) * (Q' + 1) * Real.log q ≤ diagonal_homeomorph k * J ∧ Real.log q ≤ inv_forty_mul_sixth_power k * J ∧
    Q' * Real.log q ≤ diagonal_homeomorph k * J ∧ Q' * Real.log (3 + exists_nonneg_error_bound F) ≤ diagonal_homeomorph k * J

def augmented_coordinate_log_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ inv_forty_mul_sixth_power k * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, augmented_exponents (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ augmented_variable_weight_1 (s := s) n k τ u (Sum.inl l) * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c (Sum.inl l)) - augmented_exponents (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      diagonal_homeomorph k * J) ∧
  augmented_exponents (s := s) n k q J τ z u aeval_sum_eq_zero_iff * Real.log q ≤ augmented_variable_weight_1 (s := s) n k τ u aeval_sum_eq_zero_iff * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c aeval_sum_eq_zero_iff) - augmented_exponents (s := s) n k q J τ z u aeval_sum_eq_zero_iff * Real.log q) ≤ diagonal_homeomorph k * J

def first_pair_augmented_coordinate_bounds : Prop := integer_log_size_infinite_place_laws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ inv_forty_mul_sixth_power k * J → Q' * Real.log q ≤ diagonal_homeomorph k * J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    augmented_exponents (s := s) n k q J τ z u (augmented_variable j () a) * Real.log q ≤ augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () a) * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c (augmented_variable j () a)) - augmented_exponents (s := s) n k q J τ z u (augmented_variable j () a) * Real.log q) ≤
      diagonal_homeomorph k * J

def last_pair_augmented_coordinate_bounds : Prop := integer_log_size_infinite_place_laws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ inv_forty_mul_sixth_power k * J → Q' * Real.log q ≤ diagonal_homeomorph k * J → Q' * Real.log (3 + exists_nonneg_error_bound F) ≤ diagonal_homeomorph k * J →
    (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    augmented_exponents (s := s) n k q J τ z u (augmented_variable j () a) * Real.log q ≤ augmented_variable_weight_1 (s := s) n k τ u (augmented_variable j () a) * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates (s := s) n k q J z u c (augmented_variable j () a)) - augmented_exponents (s := s) n k q J τ z u (augmented_variable j () a) * Real.log q) ≤
      diagonal_homeomorph k * J

def relative_log_height_polynomial_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (integral_transform_congruence Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ integral_transform_congruence →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, integral_polynomial_height_condition k integral_transform_congruence J (ρ i)) →
  ∀ i : base_or_paired_fiber_index κ Unit s, integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i)

def comparison_family_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : base_or_paired_fiber_index κ Unit s,
    aeval (fun l => (augmented_coordinates n k q J z u c l : F) / (q : F) ^ augmented_exponents n k q J τ z u l) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, augmented_coordinates n k q J z u c (block_coordinate_index_1 (ι := ι) s j) = z (u j)

def finite_rank_condition : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (weighted_homogenization (s := s) w E U) = weighted_homogenization (s := s) w E (MvPolynomial.map σ U)

def section_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ weighted_polynomial_index n k τ ρ i) ∧
    weighted_polynomial_index n k τ ρ i ≤ (n + 1) * k ^ 3

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

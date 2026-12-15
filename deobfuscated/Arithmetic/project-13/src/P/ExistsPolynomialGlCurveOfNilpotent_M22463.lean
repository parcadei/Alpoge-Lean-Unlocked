import P.AdmissibleVertexLabels_M47063
import P.ExistsNonzeroIntegerSpecialization_M38878
import P.SmallIntegralBasis_M83699
import P.ExistsIntegralLiftOfInteger_M71588

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

section
variable {ι κ : Type} {s : ℕ}

def indexed_variable_family (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def augmented_variable_weight_1 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : augmented_variable_index ι Unit s → ℝ := augmented_variable_weight n k τ (indexed_variable_family u)

def block_coordinate_index_1 (s : ℕ) (j : ℕ) : augmented_variable_index ι Unit s := determinant_equations_of_special_linear s j ()

def weighted_homogenization {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (augmented_variable_index ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def relativeLogHeight_1 {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    base_or_paired_fiber_index κ Unit s → MvPolynomial (augmented_variable_index ι Unit s) R
  | Sum.inl i => weighted_homogenization (exists_integral_lift_of_integer n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (augmented_variable j f 0) * X (augmented_variable j f 1),
      X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1] : Fin 2 →
          MvPolynomial (augmented_variable_index ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def exists_polynomial_gl_curve_of_nilpotent (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def indexed_integral_expression (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def augmented_coordinates (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : augmented_variable_index ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ exists_polynomial_gl_curve_of_nilpotent q (z (u j)),
      (q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def augmented_exponents (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : augmented_variable_index ι Unit s → ℕ
  | Sum.inl l => polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ l
  | Sum.inr (Sum.inl _) => polynomial_size_bound_of_real_parameter n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![exists_polynomial_gl_curve_of_nilpotent q (z (u j)), polynomial_size_bound_of_real_parameter n k q J * exists_integral_lift_of_integer n k τ (u j),
                                       exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1,
      polynomial_size_bound_of_real_parameter n k q J + 1] : Fin 4 → ℕ) a

def weighted_polynomial_index (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (exists_integral_lift_of_integer n k τ) a
end Field

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

def exists_nonneg_error_bound (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)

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
    0 ≤ transform_filtered_polynomial k γ j ∧ transform_filtered_polynomial k γ j + 1 / (trace_projected_ad_mul_ad k : ℝ) ≤ g j * (log_residue_norm (z (u j)) / (diagonal_homeomorph k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  indexed_integral_expression s z u M ≠ 0 ∧ log_residue_norm (indexed_integral_expression s z u M) ≤ trace_projected_ad_mul_ad k * (diagonal_homeomorph k * J)

def lattice_period_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ integral_transform_congruence → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, integral_polynomial_height_condition k integral_transform_congruence J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : base_or_paired_fiber_index κ Unit s, integral_polynomial_height_condition (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) ∧
    aeval (fun l => (augmented_coordinates n k q J z u c l : F) / (q : F) ^ augmented_exponents n k q J τ z u l)
        (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, augmented_coordinates n k q J z u c (block_coordinate_index_1 (ι := ι) s j) = z (u j)

def exponent_encoding_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : base_or_paired_fiber_index κ Unit s, MvPolynomial.map σ (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u i) =
      relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ weighted_polynomial_index n k τ ρ i) ∧
    weighted_polynomial_index n k τ ρ i ≤ (n + 1) * k ^ 3

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

def polynomial_witness_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (exists_integral_lift_of_integer n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : witt_vector_ring p) (z' : augmented_variable_index ι Unit s → witt_vector_ring p), m * z' aeval_sum_eq_zero_iff = 1 →
    witt_polynomial_weight_condition p n s (trace_projected_ad_mul_ad k) z' (relativeLogHeight_1 n k τ E ρ u) (block_coordinate_index_1 s) g (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ) →
    witt_polynomial_weight_condition p n s k (fun l => m ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) ρ u g τ γ

def multivariate_polynomial_hypothesis_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : witt_vector_ring p)

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

theorem field_condition_of_linear_independence (h : integral_basis_independence_condition) : arithmetic_polynomial_condition_79 :=
  fun F _ _ a u hu => h F a u hu

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility

end

end

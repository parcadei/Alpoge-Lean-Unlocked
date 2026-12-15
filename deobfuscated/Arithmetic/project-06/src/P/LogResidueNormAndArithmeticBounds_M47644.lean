import P.SevenConstraintIndex_M08980
import P.BinaryFormShearLaws_M99866

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm w_arith.ridout_form_condition

def arithmetic_polynomial_family : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (witt_lift_of_bivariate_polynomial r K G s₀ n₀ M i) = witt_lift_of_bivariate_polynomial r K (map f G) (f s₀) (f n₀) (f M) i

def witt_lift_degree_and_coeff_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, lie_hom_of_commutator (G.coeff c) ≤ o) → r * lie_hom_of_commutator s₀ ≤ o → lie_hom_of_commutator n₀ ≤ o → lie_hom_of_commutator M ≤ o →
    ∀ i, (witt_lift_of_bivariate_polynomial r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, lie_hom_of_commutator ((witt_lift_of_bivariate_polynomial r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def log_residue_norm_and_arithmetic_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y ∧ log_residue_norm x ≤ lie_hom_of_commutator x

def unit_power_eval_nonvanishing_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → witt_vector_ring p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z (disjoint_average_norm_dist_bounds p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X a ^ E)) ≠ 0

def binary_form_bezout_constant_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (binary_polynomial_component j G) ≠ 0 → 0 ≤ B →
    (∀ i, lie_hom_of_commutator ((binary_polynomial_component j G).coeff i) ≤ B) →
    ∃ (h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_loc_24364 ≠ 0 ∧
      u * bivariate_specialization (binary_polynomial_component j G) + w * Polynomial.derivative (bivariate_specialization (binary_polynomial_component j G)) = Polynomial.C h_loc_24364 ∧
      lie_hom_of_commutator h_loc_24364 ≤ 8 * q ^ 2 * (B + 1)

def exists_witt_parameters_with_distinct_residues : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_ring p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ h_loc_24364) → ∃ θ : Fin q → witt_vector_ring p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = prime_polynomial_atlas (σ (eval ![0, 1] G)) θ

def polynomial_complexity_bound_of_functions (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  combined_polynomial_complexity_bound s (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q n)) (kf (six_mul_shifted_parameter_product s q n)) 1 q n

def matrix_degree_bound_1 (B : ℕ → ℕ) (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + marked_ideal_order q n) ^ 5 * (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q n) (matrix_coordinate_polynomial_of_nondegenerate (six_mul_shifted_parameter_product s q n)) + 9 + B (polynomial_complexity_bound_of_functions s matrix_coordinate_polynomial_of_nondegenerate kf q n)) +
    B (polynomial_complexity_bound_of_functions s matrix_coordinate_polynomial_of_nondegenerate kf q n)

def number_field_polynomial_condition_5 : Prop :=
  auxiliary_number_field_polynomial_condition → exists_power_mem_weighted_poly_filtration → dedekind_factorial_bound_context_condition → ∀ (B : ℕ → ℕ) (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    prime_sequence_growth q s matrix_coordinate_polynomial_of_nondegenerate kf → polynomial_height_bound_5 B → polynomial_height_estimate q (1 / (n + 1)) (matrix_degree_bound_1 B s matrix_coordinate_polynomial_of_nondegenerate kf q n)

def arithmetic_polynomial_hypothesis_6 : Prop :=
  arithmetic_polynomial_family → witt_lift_degree_and_coeff_bounds → log_residue_norm_and_arithmetic_bounds → unit_power_eval_nonvanishing_condition → binary_form_bezout_constant_bound → exists_witt_parameters_with_distinct_residues → number_field_polynomial_condition_5

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart

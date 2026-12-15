import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm IsDedekindDomain
open Ari_102.Pri_101.PrimeSupport_2 (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def eval_bivariate {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def binary_eval_weight (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (eval_bivariate G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev SevenIndexConstraint (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace SevenIndexConstraint
variable {r : ℕ}
abbrev auxiliary_variable_polynomial_transform : SevenIndexConstraint r := .inl 0
abbrev exists_common_polynomial_denominator : SevenIndexConstraint r := .inl 1
abbrev beta : SevenIndexConstraint r := .inl 2
abbrev exists_quartic_duplication_matrix : SevenIndexConstraint r := .inl 3
abbrev left_index_constraint : SevenIndexConstraint r := .inl 7
abbrev right_index_constraint : SevenIndexConstraint r := .inl 8
end SevenIndexConstraint

def polynomial_index_count (s l m : ℕ) : ℕ := 2 * cross_ratios_in_subfield m * (l + s)
def number_field_size_bound_1 (s l m : ℕ) : ℕ := cross_ratios_in_subfield m * (l - (2 * s + 1))
def scaled_arithmetic_degree_difference (r s l m : ℕ) : ℕ := cross_ratios_in_subfield m * ((r - 1) * l - (s + 1) * r)
def arithmetic_degree_bound_4 (s l m : ℕ) : ℕ := (m + 1) * polynomial_index_count s l m
def arithmetic_growth_bound (q m : ℕ) : ℕ := 4 * q * (m + 1)
def lifting_degree_bound (q s l m : ℕ) : ℕ := arithmetic_growth_bound q m * number_field_size_bound_1 s l m
def arithmetic_growth_bound_1 (q s l m κ : ℕ) : ℕ := lifting_degree_bound q s l m + κ + 1
def geometric_stage_bound (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => number_field_size_bound_1 s l m
  | j + 1 => (8 * d) ^ (j + 1) * arithmetic_growth_bound_1 q s l m κ
def family_evaluation (q r : ℕ) (τ : SevenIndexConstraint r → ℝ) : ℝ :=
  max (τ SevenIndexConstraint.auxiliary_variable_polynomial_transform) (max (τ SevenIndexConstraint.exists_common_polynomial_denominator) ((r * τ SevenIndexConstraint.beta + τ SevenIndexConstraint.exists_quartic_duplication_matrix) / q))
def recursive_weight_bound_1 (d q r s l m κ : ℕ) (τ : SevenIndexConstraint r → ℝ) : ℕ → ℝ
  | 0 => d * ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta)
  | j + 1 => (d * (lifting_degree_bound q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (geometric_stage_bound d q s l m κ (i + 1) : ℝ)) *
      family_evaluation q r τ
def theta_table_size (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1))

section The_100
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def witt_coordinate_lift_of_vector_1 (θ : WittVector p K) (e : ℕ) : WittCoordinateLift p (Fin 2) (Pol_101 K (exponent_vector 3 (m + 1))) :=
  ![exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0,
    WittVector.map (C : K →+* Pol_101 K (exponent_vector 3 (m + 1))) θ * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0 +
      exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2]

def witt_weight_submodule_1 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  ⨅ I : Mat_100 (exponent_vector 2 (m + 1)), (filtered_polynomial_space p K m (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I)).comap
    ((ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e)).toLinearMap ∘ₗ D p K I)

def witt_family_submodule {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  weight_filtration_1 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        witt_weight_submodule_1 p K m (θ v) e (T * ((e - 1) * l - s * e))

def witt_polynomial_submodule {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ witt_family_submodule p K m θ r l T s, ∃ A ∈ weight_filtration_1 p _ K 1 δ, x = P * A}

end The_100

def arithmetic_parameter_condition (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      disjoint_average_norm_dist_bounds p _ K h ∈ witt_polynomial_submodule p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def prime_sequence_growth (q s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) : Prop := ∀ l, arithmetic_parameter_condition q s l (matrix_coordinate_polynomial_of_nondegenerate l) (kf l)

end w_arith.ridout_form_condition

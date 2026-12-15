module
public import P.AuxiliaryPolynomialRelations_M69152

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.translated_modular_norm

def marked_ideal_order (q t : ℕ) : ℕ := 6 * q * (t + 1)
def six_mul_shifted_parameter_product (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def combined_polynomial_complexity_bound (s m κ d q t : ℕ) : ℕ := theta_table_size d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ
def recursive_complexity_bound (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d + 2 * Q + 1) * cF d q (marked_ideal_order q t) + J₀ + Q + 1

def seven_index_weight (q r : ℕ) (h o A J : ℝ) (w : SevenIndexConstraint r → ℝ) (x : SevenIndexConstraint r) : ℝ :=
  if x = SevenIndexConstraint.auxiliary_variable_polynomial_transform ∨ x = SevenIndexConstraint.exists_common_polynomial_denominator then (h + o) / J
  else if x = SevenIndexConstraint.beta then (q * h - A + o) / (r * J)
  else if x = SevenIndexConstraint.exists_quartic_duplication_matrix then (A + o) / J else w x

def binary_monomial_value (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * arithmetic_growth_bound q m + 9 * d * q) * h

def initial_weight_margin_bound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : SevenIndexConstraint (marked_ideal_order q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) 0 ∧
    recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) 0 +
        1 / (combined_polynomial_complexity_bound s m κ d q t : ℝ) ≤
      number_field_size_bound_1 s (six_mul_shifted_parameter_product s q t) m *
        (d * (arithmetic_growth_bound q m * (h - o) + (1 - 2 / (marked_ideal_order q t : ℝ)) * A - N - o) / binary_monomial_value d q m h)

def geometric_stage_weight_margin_bound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : SevenIndexConstraint (marked_ideal_order q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) j ∧
      recursive_weight_bound_1 d q (marked_ideal_order q t) s (six_mul_shifted_parameter_product s q t) m κ (seven_index_weight q (marked_ideal_order q t) h o A (binary_monomial_value d q m h) w) j +
          1 / (combined_polynomial_complexity_bound s m κ d q t : ℝ) ≤
        geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ j * (d * (h - o) / binary_monomial_value d q m h)

def has_algebraic_point : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ j ≤ combined_polynomial_complexity_bound s m κ d q t) ∧
    Fintype.card (SevenIndexConstraint (marked_ideal_order q t)) ≤ combined_polynomial_complexity_bound s m κ d q t ∧ 5 ≤ combined_polynomial_complexity_bound s m κ d q t ∧ d + 1 ≤ combined_polynomial_complexity_bound s m κ d q t ∧
    m + 1 ≤ combined_polynomial_complexity_bound s m κ d q t ∧ q + (marked_ideal_order q t) ^ 4 + arithmetic_growth_bound q m + 1 ≤ combined_polynomial_complexity_bound s m κ d q t ∧
    2 ≤ marked_ideal_order q t ∧ 5 * s + 2 ≤ six_mul_shifted_parameter_product s q t ∧
    10 * d * (2 * arithmetic_growth_bound q m + 9 * d * q) ≤ combined_polynomial_complexity_bound s m κ d q t

def relation_coeff_weight_filtration : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (rational_shadow_estimate R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def auxiliary_coefficient_bound_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, lie_hom_of_commutator (G.coeff c) ≤ o) → r * derivation_finset_prod s₀ ≤ o → derivation_finset_prod n₀ ≤ o → derivation_finset_prod M ≤ o →
    ∀ i c, lie_hom_of_commutator ((rational_shadow_estimate (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def witt_vector_evaluation_identity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : BlowupSequenceOpenCover p K d q),
    (∀ i, L.gram_form_eq_quadratic_of_sum i = map (σ i) G) → (∀ i, L.witt_triples i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* Pol_101 K (polynomial_multi_index d r m))).comp (σ x.2))
        (fun y => exists_universal_support_polynomial p (polynomial_multi_index d r m) K (y, x.2)) (rational_shadow_estimate (𝓞 F) r K' G s₀ n₀ M x.1)) =
      witt_coordinate_lift p K d r m (L.witt_constraint_polynomials r K')

def exists_witt_specialization : Prop :=
  witt_linear_factorization_1 → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = eval_bivariate G 0 1 * h_loc_24364 →
      u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : BlowupSequenceOpenCover p (PrimeLocalAnalysis.padic_matrix_set_transform p) d q, (∀ i, L.gram_form_eq_quadratic_of_sum i = map (σ i) G) ∧
        ∀ i, L.witt_triples i = ![(s₀ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), n₀, M]

def witt_eval_ne_zero_of_norm_not_dvd_by_prime : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (z : SevenIndexConstraint r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z SevenIndexConstraint.auxiliary_variable_polynomial_transform) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (polynomial_multi_index d r m) (fun x => σ x.2 (z x.1))
      (disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (∏ i, X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ e i)) ≠ 0

def PoleBoundData : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, is_field_bound cF → number_field_polynomial_condition_17 → witt_linear_factorization_1 → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    arithmetic_parameter_condition q s (six_mul_shifted_parameter_product s q t) m κ →
    uniform_parameter_bounds d (SevenIndexConstraint (marked_ideal_order q t)) (Fin 5) (m + 1) (d + 1) (combined_polynomial_complexity_bound s m κ d q t) J₀ Q →
    prime_ideal_bound_condition_2 d q (1 / (t + 1)) (recursive_complexity_bound cF s m d q t J₀ Q)

def pole_bound_data_of_witt_specialization : Prop :=
  initial_weight_margin_bound → geometric_stage_weight_margin_bound → has_algebraic_point → relation_coeff_weight_filtration → auxiliary_coefficient_bound_1 → witt_vector_evaluation_identity → exists_witt_specialization → witt_eval_ne_zero_of_norm_not_dvd_by_prime → PoleBoundData

end w_arith.ridout_form_condition

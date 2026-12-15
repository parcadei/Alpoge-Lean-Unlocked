module
public import P.PolynomialBoundIffRealParameter_M35311
public import P.DegreeGrowthBound_M10391

@[expose] public section

namespace w_arith.Roth_1

def level_degree_growth_bound (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def level_elimination_degree_bound (n d t : ℕ) : ℕ :=
  (level_degree_growth_bound n d t ^ 2 + 1) * (polynomial_elimination_degree_bound n d t + (d + 2 * degree_growth_bound_6 d t + 2) ^ 8 + 1) + 2 * level_degree_growth_bound n d t ^ 2 + 7

def iterated_degree_bound_of_growth_function (B : ℕ → ℕ) (n d t : ℕ) : ℕ := elimination_degree_bound (auxiliary_degree_bound (B (level_elimination_degree_bound n d t)) (B (level_elimination_degree_bound n d t)) (level_elimination_degree_bound n d t)) d

def derived_uniform_bound (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (degree_growth_bound_3 (d + 2) t) (d + 2) (unary_polynomial_degree_bound t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * degree_growth_bound_3 (d + 2) t

def iterated_degree_bound_3 (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end w_arith.Roth_1

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

abbrev level_polynomial_data (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev level_polynomial_index (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev bounded_index_type (R : ℕ) : Type := Fin 2 ⊕ Fin R

def binary_variable_index (R : ℕ) (i : Fin 2) : level_polynomial_data R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def level_polynomial (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : level_polynomial_index R → MvPolynomial (level_polynomial_data R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (binary_variable_index R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def auxiliary_substitution (R : ℕ) : ℕ → bounded_index_type R → MvPolynomial (level_polynomial_data R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def initial_weight_vector (R μ K g t₀ : ℕ) : ℕ → bounded_index_type R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def integer_parameter_bound (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def distinguished_relation_term (a₀ y m : ℤ) : ℕ := y.natAbs / integer_parameter_bound a₀ y m

def congruence_bound (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ distinguished_relation_term a₀ y m), l ^ m.natAbs.factorization l

def iterate_weight_profile_1 (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def valuation_exponent_quotient (r v : ℕ) : ℕ := v / iterate_weight_profile_1 r v

def integer_specialization_bound (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (congruence_bound a₀ y m).primeFactors.filter (fun l => valuation_exponent_quotient r (m.natAbs.factorization l) = e),
    l ^ iterate_weight_profile_1 r (m.natAbs.factorization l)

def bivariate_coefficient_vector (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : level_polynomial_data (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, exists_partial_specialization_lift F x y, distinguished_relation_term (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y), integer_parameter_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y)]
    fun q => if q.2 = 0 then (integer_specialization_bound r q.1 (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ)
      else exists_partial_specialization_lift F x y / (integer_specialization_bound r q.1 (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (q.1 : ℕ)

def level_polynomial_weight_condition (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : level_polynomial_data R → ℤ)
    (τ : level_polynomial_data R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
      (fun j => aeval (exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (level_polynomial F R j)) τ (initial_tail_weight γ₀ γ₁)
      (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution R j f)) ^
        initial_weight_vector R (n - 1) K (3 * h) t₀ j f) 2,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data R => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) P ≠ 0

def effective_polynomial_bound (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ derivation_finset_prod D ≤ k * (1 + Real.log (CompatibleTorsionAction F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → exists_partial_specialization_lift F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * exists_partial_specialization_lift F x y * D →
  ∀ (lam s M : ℝ) (τ : level_polynomial_data (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    level_polynomial_weight_condition p n k (r ^ 2 + 1) K h t₀ F (bivariate_coefficient_vector r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def effective_polynomial_estimate_1 (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def admissible_degree_condition (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, effective_polynomial_estimate_1 n d (level_elimination_degree_bound n d t) (level_degree_growth_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      effective_polynomial_bound n d (level_elimination_degree_bound n d t) (level_degree_growth_bound n d t) K h e t₀

def polynomial_bound_condition_1 : Prop := admissible_degree_condition effective_ridout_condition_1

def polynomial_approximation_condition_7 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → exists_partial_specialization_lift F x y ≠ 0 →
    C * (1 + Real.log (CompatibleTorsionAction F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < projective_height_1 (n - 1) (exists_partial_specialization_lift F x y)

def polynomial_approximation_criterion : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → effective_polynomial_estimate_1 n d k r K h e t₀ (κ + β) β →
    effective_polynomial_bound n d k r K h e t₀ →
    DifferentialHypotheses (level_polynomial_data (r ^ 2 + 1)) (level_polynomial_index (r ^ 2 + 1)) (bounded_index_type (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 → polynomial_approximation_condition_7 n d κ β (auxiliary_degree_bound J₀ Q k) F

def polynomial_reduction_property_1 : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 → polynomial_approximation_condition_7 n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_form_size_condition n d κ β (elimination_degree_bound C d) F

def admissible_bound_of_complexity_condition : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), admissible_complexity_condition adm C → admissible_bound_condition adm C

def weight_filtration_condition : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), admissible_bound_condition adm C → admissible_polynomial_bound_1 adm C

def polynomial_atlas_property : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, admissible_bound_condition degree_dimension_condition C → RidoutWith_1 (derived_uniform_bound C)

def local_polynomial_lift_condition : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, admissible_complexity_condition degree_dimension_condition C → ridout_bound_at_reciprocal_successors (iterated_degree_bound_3 C)

def degree_growth_condition_7 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, admissible_complexity_condition degree_dimension_condition C → admissible_bound_condition degree_dimension_condition C →
  polynomial_system_bounds_1 degree_growth_bound_3 (fun d t => C (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t)) ∧ uniform_system_bounds degree_growth_bound_3 (fun d t => C (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t))

def effective_ridout_of_degree_dimension : Prop := ∀ (n d : ℕ) (κ : ℝ), degree_dimension_condition n d κ → effective_ridout_condition_1 n d κ

end w_arith.Roth_1

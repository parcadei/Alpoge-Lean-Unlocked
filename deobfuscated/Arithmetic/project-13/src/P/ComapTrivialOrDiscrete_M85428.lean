import P.AuxiliaryPolynomialRelations_M09725
import P.SemilinearDegreeTransfer_M10167
import P.SevenConstraintIndex_M08980
import P.SubmoduleMulMono_M14841

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

abbrev SevenIndexConstraint (r : ℕ) : Type := polynomial_parameter_space_1 r

namespace SevenIndexConstraint
variable {r : ℕ}
abbrev auxiliary_variable_polynomial_transform : SevenIndexConstraint r := .inl 0
abbrev exists_common_polynomial_denominator : SevenIndexConstraint r := .inl 1
abbrev beta : SevenIndexConstraint r := .inl 2
abbrev exists_quartic_duplication_matrix : SevenIndexConstraint r := .inl 3
abbrev zeta : SevenIndexConstraint r := .inl 4
abbrev complex_derivative_term : SevenIndexConstraint r := .inl 5
abbrev com_108 : SevenIndexConstraint r := .inl 6
abbrev lead : SevenIndexConstraint r := .inl 7
abbrev left_index_constraint : SevenIndexConstraint r := .inl 8
abbrev right_index_constraint : SevenIndexConstraint r := .inl 9
abbrev weighted_sum_on_count_fibre (j : Fin (r ^ 2 + 1)) : SevenIndexConstraint r := .inr j
end SevenIndexConstraint

abbrev block_index (r m : ℕ) : SevenIndexConstraint r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def witt_lift_of_constraints (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    WittCoordinateLift p (Fin 5) (Pol_101 K (block_index r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K) (ρ j)

def witt_relation_span (k : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    Submodule K (Pol_101 K (block_index r m)) :=
  associated_submodule_2 p K (m + 1) k (witt_lift_of_constraints p K r m ρ)

def idempotent_block_polynomial (y : SevenIndexConstraint r) : Pol_101 K (block_index r m) := disjoint_average_norm_dist_bounds p (block_index r m) K (X y)

def binary_witt_lift_1 : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
  ![exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform, exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator]

def witt_constraint_polynomials_1 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K) :=
  witt_lift_of_bivariate_polynomial r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def eval_witt_bivariate (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (Pol_101 K (block_index r m)) :=
  eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (binary_witt_lift_1 p K r m) G

def witt_block_coordinate {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (Pol_101 K (block_index r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator - WittVector.map C (θ w) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform)

end

def family_evaluation (q r : ℕ) (τ : SevenIndexConstraint r → ℝ) : ℝ :=
  max (τ SevenIndexConstraint.auxiliary_variable_polynomial_transform) (max (τ SevenIndexConstraint.exists_common_polynomial_denominator) ((r * τ SevenIndexConstraint.beta + τ SevenIndexConstraint.exists_quartic_duplication_matrix) / q))

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_weight_submodule_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts semilinear_degree_transfer relation_term_weight_2)

def block_power_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (I : Mat_100 (exponent_vector 2 (m + 1))) (y : SevenIndexConstraint r)
    (L U : WittVector p (Pol_101 K (block_index r m)))
    (N : ℕ), P ∈ witt_weight_submodule_1 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (U.coeff j).vars) →
    ∃ R : Pol_101 K (block_index r m),
      ev K (exponent_vector 2 (m + 1)) ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U]
          (D p K I P) =
        idempotent_block_polynomial p K r m y ^ N * R

def mv_polynomial_coordinate_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) (N : ℕ)
      (Q R : Pol_101 K (block_index r m))
    (ω : SevenIndexConstraint r → ℝ) (γ : ℝ), Q = idempotent_block_polynomial p K r m y ^ N * R → Q ∈ weight_filtration_1 p (block_index r m) K ω γ →
    R ∈ weight_filtration_1 p (block_index r m) K ω (γ - N * ω y)

def product_of_powers_dvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → SevenIndexConstraint r) (N : Fin n → ℕ)
    (Q : Pol_101 K (block_index r m)), Function.Injective y → (∀ j, ∃ R, Q = idempotent_block_polynomial p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, idempotent_block_polynomial p K r m (y j) ^ N j) * R

def weighted_filtration_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : Pol_101 K (exponent_vector 2 (m + 1)))
    (x : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)))
    (w : WittVector p (Pol_101 K (block_index r m))) (D' Λ Γ : ℝ),
    P ∈ weight_filtration_1 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w]) P -
        eval_polynomial_on_witt_lifts p K m P x ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ) * D')

def polynomial_degree_bound_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (Pol_101 K (block_index r m))),
    WittVector.truncate (m + 1) (witt_block_coordinate p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) +
          eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def multivariate_elimination_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (Pol_101 K (block_index r m))) (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (witt_block_coordinate p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform).coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w).coeff j ∈ weight_filtration_1 p (block_index r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m)) →
    (witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (binary_witt_lift_1 p K r m) P -
        ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          eval_polynomial_on_witt_lifts p K m P
            ![WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) + Y * w]
            ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def multivariate_polynomial_degree_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : Pol_101 K (exponent_vector 2 (m + 1))) (y : SevenIndexConstraint r) (L U : WittVector p (Pol_101 K (block_index r m)))
    (E' : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) (N : ℕ), P ∈ witt_weight_submodule_1 p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) ∉ (U.coeff j).vars) →
    ∃ R, eval_polynomial_on_witt_lifts p K m P ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] E' =
        idempotent_block_polynomial p K r m y ^ N * R

def mapped_polynomial_mem_witt_relation_span : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (semilinear_degree_transfer p K m) (ρ j)) ∈ witt_relation_span p K r m k ρ

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_family_submodule witt_polynomial_submodule lifting_degree_bound scaled_arithmetic_degree_difference number_field_size_bound_1 arithmetic_growth_bound polynomial_index_count theta_table_size)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_atlas_condition polynomial_relation_hypothesis_3 polynomial_expansion_condition polynomial_system_vanishing_condition relation_term_weight_2 polynomial_complexity_bound_1)
open w_arith.ridout_form_condition (polynomial_atlas_condition)
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def seven_index_polynomial (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (SevenIndexConstraint r) K :=
  ∏ j, X (SevenIndexConstraint.weighted_sum_on_count_fibre j) ^ (ex r j - 1)

def polynomial_relation_condition_2 : Prop := witt_atlas_condition → polynomial_relation_hypothesis_3 → multivariate_elimination_condition → multivariate_polynomial_degree_condition → polynomial_expansion_condition →
    mv_polynomial_coordinate_condition →
  polynomial_atlas_condition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ : ℕ),
    P ∈ witt_family_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀ →
    ∃ WittCoordinateLift : Pol_101 K (block_index r m),
      idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * ev K _ (binary_witt_lift_1 p K r m) P -
          idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift ∈
        witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) *
          weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
      WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
      ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
        WittCoordinateLift ∈ weight_filtration_1 p (block_index r m) K τ
          ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ SevenIndexConstraint.beta)

def multivariate_degree_bound_3 : Prop := witt_atlas_condition → polynomial_relation_hypothesis_3 → multivariate_elimination_condition → multivariate_polynomial_degree_condition → product_of_powers_dvd →
    polynomial_atlas_condition →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : Pol_101 K (exponent_vector 2 (m + 1))) (N₀ : ℕ),
    P ∈ witt_family_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (relation_term_weight_2 p (exponent_vector 2 (m + 1))) N₀ →
    ev K _ (binary_witt_lift_1 p K r m) P ∈
      (Submodule.span K {disjoint_average_norm_dist_bounds p (block_index r m) K (seven_index_polynomial K r) ^ number_field_size_bound_1 s l m} ⊔
          witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
        weight_filtration_1 p (block_index r m) K 1 (polynomial_complexity_bound_1 q r s l m κ : ℝ)

def polynomial_relation_condition_7 : Prop := polynomial_system_vanishing_condition → polynomial_relation_condition_2 → multivariate_degree_bound_3 → mapped_polynomial_mem_witt_relation_span →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    disjoint_average_norm_dist_bounds p _ K h ∈ witt_polynomial_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (WittCoordinateLift A : Fin n → Pol_101 K (block_index r m)),
      idempotent_block_polynomial p K r m SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m *
            disjoint_average_norm_dist_bounds p (block_index r m) K (aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) -
          ∑ j, idempotent_block_polynomial p K r m SevenIndexConstraint.beta ^ scaled_arithmetic_degree_difference r s l m * WittCoordinateLift j * A j ∈
        witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) *
          weight_filtration_1 p (block_index r m) K 1 (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weight_filtration_1 p (block_index r m) K 1 κ ∧
          WittCoordinateLift j ∈ weight_filtration_1 p (block_index r m) K 1 (2 * polynomial_complexity_bound_1 q r s l m κ : ℝ) ∧
        (∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
          WittCoordinateLift j ∈ weight_filtration_1 p (block_index r m) K τ
            ((lifting_degree_bound q s l m + polynomial_index_count s l m) * family_evaluation q r τ - scaled_arithmetic_degree_difference r s l m * τ
                SevenIndexConstraint.beta)) ∧
        WittCoordinateLift j ∈ (Submodule.span K {idempotent_block_polynomial p K r m SevenIndexConstraint.lead ^ number_field_size_bound_1 s l m} ⊔
            witt_relation_span p K r m k (witt_constraint_polynomials_1 p K r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
          weight_filtration_1 p (block_index r m) K 1 (4 * polynomial_complexity_bound_1 q r s l m κ : ℝ)

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (witt_polynomial_submodule lifting_degree_bound arithmetic_growth_bound theta_table_size recursive_weight_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (polynomial_system_vanishing_condition)

def prime_block_hypotheses (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : witt_vector_ring p) (θ : Fin n → witt_vector_ring p)
    (s₀ n₀ M : witt_vector_ring p)
    (τ : SevenIndexConstraint r → ℝ) : ℕ → Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) :=
  weighted_poly_filtration p (m + 1) k (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) (prime_polynomial_atlas g₀ θ) s₀ n₀ M) (parameter_index_sequence r)
      (polynomial_stage_bound_1 q s l m κ) τ
    (recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r))

def bounded_degree_certificate : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (SevenIndexConstraint r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ δ = aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h * Q₁ + X
          SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ G * Q₂ +
        (X SevenIndexConstraint.left_index_constraint * X SevenIndexConstraint.auxiliary_variable_polynomial_transform + X SevenIndexConstraint.right_index_constraint * X SevenIndexConstraint.exists_common_polynomial_denominator - C c) * Q₃

def polynomial_weight_filtration_estimate : Prop := polynomial_system_vanishing_condition → polynomial_relation_condition_2 → multivariate_degree_bound_3 → mapped_polynomial_mem_witt_relation_span → polynomial_relation_condition_7 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_ring p) (θ : Fin q → witt_vector_ring p) (s₀ n₀ M : witt_vector_ring p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) h ∈ witt_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
    disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * aeval
            ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h) ∈
      (prime_block_hypotheses p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        witt_relation_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m k
            (witt_constraint_polynomials_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M)) *
      weight_filtration_1 p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((theta_table_size 1 q r s l m κ / 2 : ℕ) : ℝ)

def weighted_ideal_estimate_1 : Prop := mapped_polynomial_mem_witt_relation_span → bounded_degree_certificate →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → theta_table_size 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_ring p) (θ : Fin q → witt_vector_ring p) (s₀ n₀ M : witt_vector_ring p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)) ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (X SevenIndexConstraint.auxiliary_variable_polynomial_transform) ^ polynomial_stage_bound_1 q s l m κ 1} ⊔
        witt_relation_span p (PrimeLocalAnalysis.padic_matrix_set_transform p) r m k
            (witt_constraint_polynomials_1 p (PrimeLocalAnalysis.padic_matrix_set_transform p) r (arithmetic_growth_bound q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h)}) *
      weight_filtration_1 p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((theta_table_size 1 q r s l m κ / 2 : ℕ) : ℝ)

def block_weight_filtration_membership : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : SevenIndexConstraint r → ℝ, (∀ x, 0 ≤ τ x) →
      disjoint_average_norm_dist_bounds p (block_index r m) K (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)) ∈ weight_filtration_1 p (block_index r m) K 1
              (theta_table_size 1 q r s l m κ : ℝ) ∧
      disjoint_average_norm_dist_bounds p (block_index r m) K (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)) ∈
        weight_filtration_1 p (block_index r m) K τ (recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r) 1)

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition (lifting_degree_bound arithmetic_growth_bound theta_table_size geometric_stage_bound arithmetic_growth_bound_1 arithmetic_degree_bound_4 recursive_weight_bound_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (polynomial_system_vanishing_condition)

theorem prime_bound_of_polynomial_vanishing (h_loc_16911 : polynomial_system_vanishing_condition) (h_arg_10534 : polynomial_relation_condition_2) (h_loc_15041 : multivariate_degree_bound_3) (h_arg_5862 : mapped_polynomial_mem_witt_relation_span)
    (h_ne_79 : polynomial_relation_condition_7) (h_arg_11005 : polynomial_weight_filtration_estimate) (h_loc_22327 : bounded_degree_certificate) (h_loc_22189 : weighted_ideal_estimate_1)
    (h_loc_12608 : block_weight_filtration_membership) : exists_power_mem_weighted_poly_filtration := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ (1 + 1) := by
    unfold geometric_stage_bound arithmetic_growth_bound_1; positivity
  have hSB : theta_table_size 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s l m κ
          (1 + 1)) := rfl
  have rea_104 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ geometric_stage_bound 1 q s l m κ (1 + 1) := by
      unfold geometric_stage_bound arithmetic_growth_bound_1
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, log_height_linear_family, hhom, hδ, hmem⟩ := hC p (PrimeLocalAnalysis.padic_matrix_set_transform p) θ (r ^ 2) hθ rea_104 hκ
  refine ⟨lifting_degree_bound q s l m + δ, ?_⟩
  have h_le_515 : 2 * (theta_table_size 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_arg_11005 h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 h_ne_79 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := h_loc_22189 h_arg_5862 h_loc_22327 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ log_height_linear_family hhom hδ
  obtain ⟨h2, h3⟩ := h_loc_12608 q s l m κ r hq hr p (PrimeLocalAnalysis.padic_matrix_set_transform p) δ hδ τ hτ
  have key := w_arith.A.filtered_derivative_induction (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : SevenIndexConstraint r => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (witt_lift_of_bivariate_polynomial r (arithmetic_growth_bound q m) (prime_polynomial_atlas g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := recursive_weight_bound_1 1 q r s l m κ (τ ∘ seven_constraint_index r))
    (U := fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (parameter_index_sequence r j)) ^ polynomial_stage_bound_1 q s l m κ j)
    (F := fun j => if j = 0 then
      disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p)
              (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ lifting_degree_bound q s l m * aeval ![X SevenIndexConstraint.auxiliary_variable_polynomial_transform, X SevenIndexConstraint.exists_common_polynomial_denominator] h)
      else disjoint_average_norm_dist_bounds p (block_index r m) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X SevenIndexConstraint.auxiliary_variable_polynomial_transform ^ (lifting_degree_bound q s l m + δ)))
    (d := 1) le_rfl h_le_515 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨w_arith.A.weight_filtration_mono_1 (by exact_mod_cast hk) h2, h3⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

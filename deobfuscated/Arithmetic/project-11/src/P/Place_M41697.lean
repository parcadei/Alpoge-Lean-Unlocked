import P.ExistsChartForParameterFiber_M53904
import P.EtaleSolution_M71087
import P.AffineRelationSystem_M56484
import P.ExistsBoundedIntEvalNeZero_M71008
import P.MatrixListProdBound_M52671
import P.DisjointAverageNormDistBounds_M58801

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace w_arith.weighted_order_bound
open Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

abbrev bid_100 (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place_1 (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def gram_form_eq_quadratic_of_sum (r : ℕ) : Fin 3 → MvPolynomial (bid_100 r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def rational_shadow_estimate (r : ℕ) (v : Fin 3) : MvPolynomial (bid_100 r) ℤ :=
  gram_form_eq_quadratic_of_sum r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def exists_alg_closed_valuation_extension (r : ℕ) : ℕ → Place_1 r → MvPolynomial (bid_100 r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => gram_form_eq_quadratic_of_sum r i.succ
  | _, _ => 1
def place_degree_bound (r m D κ : ℕ) : ℕ → Place_1 r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def recursive_weight_bound_1 {r : ℕ} (D N κ : ℕ) (τ : bid_100 r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def cubic_place_bound (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def bounded_atlas_submodule (D N : ℕ) : Submodule K (Pol_101 K (exponent_vector 2 (m + 1))) :=
  weight_filtration_1 p _ K 1 N ⊓ (⨅ i : Fin 2, weight_filtration_1 p _ K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), weighted_exponent_subspace p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def exponent_substitution : Pol_101 K (exponent_vector 2 (m + 1)) →ₐ[K] Pol_101 K fun _ : bid_100 r => m + 1 :=
  ev K _ fun i => exists_universal_support_polynomial p (fun _ : bid_100 r => m + 1) K (.inl i)
def triple_witt_coordinates : WittCoordinateLift p (Fin 3) (Pol_101 K fun _ : bid_100 r => m + 1) :=
  fun v => aeval (exists_universal_support_polynomial p (fun _ : bid_100 r => m + 1) K) (rational_shadow_estimate r v)
def weighted_coordinate_set (D N κ k : ℕ) (τ : bid_100 r → ℝ) : ℕ → Submodule K (Pol_101 K fun _ : bid_100 r => m + 1) :=
  null p K (m + 1) k (triple_witt_coordinates p K r m) τ (recursive_weight_bound_1 D N κ τ)
    fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom K) (exists_alg_closed_valuation_extension r j f)) ^ place_degree_bound r m D κ j f
end Prime

def The_100 (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) h ∈ bounded_atlas_submodule p (padic_matrix_set_transform p) r m D N * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 δ

def theta_value_table_of_measure_scale_bounds : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  witt_lift_polynomial_condition.FiniteMeasureScaleBounds 3 m D i N T → The_100 r m D N (MultivariatePolynomialCoefficients.polynomial_rank_bound 2 m N)

def exponent_substitution_filtration_and_rename : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : bid_100 r → ℝ) (γ : ℝ) (P : Pol_101 K (exponent_vector 2 (m + 1))), P ∈ weight_filtration_1 p _ K (fun i => τ (.inl i)) γ →
    exponent_substitution p K r m P ∈ weight_filtration_1 p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, exponent_substitution p K r m (disjoint_average_norm_dist_bounds p _ K f) = disjoint_average_norm_dist_bounds p _ K (rename Sum.inl f)

def triple_witt_substitution_formula : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] Pol_101 K fun _ : bid_100 r => m + 1,
    ψ (X (relation_term_value m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : Pol_101 K (exponent_vector 3 (m + 1))), 0 ≤ γ → Q ∈ weight_filtration_1 p _ K 1 γ → ψ Q ∈ weight_filtration_1 p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : Pol_101 K (exponent_vector 2 (m + 1)), exponent_substitution p K r m P =
      ev K _ (WittCoordinateLift.map (ψ : _ →+* _) (joint_or_coordinate_function p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (triple_witt_coordinates p K r m v)) P

def polynomial_gluing_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : Pol_101 K (exponent_vector 2 (m + 1))), 0 ≤ γ → P ∈ weight_filtration_1 p _ K 1 γ →
    ev K _ (joint_or_coordinate_function p K m v e) P ∈ weight_filtration_1 p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : Pol_101 K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ weight_filtration_1 p _ K 1 γ →
    ev K _ (triple_witt_coordinates p K r m) Q ∈ weight_filtration_1 p _ K 1 ((r ^ 2 + 1) * γ)

def place_exponent_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : Pol_101 K (exponent_vector 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ weight_filtration_1 p _ K 1 N → P ∈ weighted_exponent_subspace p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → exponent_substitution p K r m P ∈
    (Submodule.span K {disjoint_average_norm_dist_bounds p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ associated_submodule_2 p K (m + 1) k (triple_witt_coordinates p K r m)) *
      weight_filtration_1 p _ K 1 k

def polynomial_weight_filtration_estimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : bid_100 r → ℝ), 1 ≤ m →
  2 * D ≤ N → cubic_place_bound r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ bounded_atlas_submodule p K r m D N,
    exponent_substitution p K r m P ∈ weighted_coordinate_set p K r m D N κ k τ 1

def polynomial_reduction_hypothesis_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : bid_100 r → ℝ), The_100 r m D N κ →
  1 ≤ m → 2 * D ≤ N → cubic_place_bound r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ weighted_coordinate_set p (padic_matrix_set_transform p) r m D N κ k τ 2

def place_mv_polynomial_condition : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (AbcStatement_1.naturalRadical_1 x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def negligible_height_estimates : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, has_negligible_height k Q J (rational_shadow_estimate r v)) ∧ ∀ j f, has_negligible_height k Q J (exists_alg_closed_valuation_extension r j f)

def BoundedSpecialization (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def polynomial_reduction_conclusion : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → BoundedSpecialization j r m D N → cubic_place_bound r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (AbcStatement_1.naturalRadical_1 (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : bid_100 r → ℤ) (τ : bid_100 r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ w_arith.derivation_finset_prod (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (rational_shadow_estimate r v) = 0) ∧
    ∀ s < 2, (∀ f, place_degree_bound r m D κ s f ≤ k ∧ 0 < eval z (exists_alg_closed_valuation_extension r s f) ∧ w_arith.derivation_finset_prod (eval z (exists_alg_closed_valuation_extension r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (exists_alg_closed_valuation_extension r s f)) (eval z (exists_alg_closed_valuation_extension r s f'))) ∧ 0 ≤ recursive_weight_bound_1 D N κ τ s ∧
      recursive_weight_bound_1 D N κ τ s + 1 / k ≤ ∑ f, place_degree_bound r m D κ s f * (w_arith.derivation_finset_prod (eval z (exists_alg_closed_valuation_extension r s f)) / (4 * Real.log c))

def place_polynomial_bound_condition (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement_1.naturalRadical_1 (a * b * c))

def polynomial_bound_of_theta_value_table : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → BoundedSpecialization j r m D N → cubic_place_bound r N κ ≤ k →
  2 ≤ B → The_100 r m D N κ → DifferentialHypotheses (bid_100 r) (Fin 3) (Place_1 r) (m + 1) 2 k B B → place_polynomial_bound_condition j B

def substitution_of_integral_polynomial_tests : Prop := witt_lift_polynomial_condition.multivariate_polynomial_hypothesis_3 → MultivariatePolynomialCoefficients.IntegralPolynomialTests → theta_value_table_of_measure_scale_bounds
def polynomial_extension_hypothesis : Prop := triple_witt_substitution_formula → polynomial_gluing_condition → place_exponent_condition
def place_polynomial_vanishing_condition : Prop := exponent_substitution_filtration_and_rename → place_exponent_condition → polynomial_weight_filtration_estimate
def polynomial_extension_bound_1 : Prop := exponent_substitution_filtration_and_rename → polynomial_weight_filtration_estimate → polynomial_reduction_hypothesis_1
def polynomial_extension_reduction : Prop := place_mv_polynomial_condition → polynomial_reduction_conclusion
def polynomial_extension_comparison : Prop := negligible_height_estimates → polynomial_reduction_conclusion → polynomial_reduction_hypothesis_1 → polynomial_bound_of_theta_value_table

end w_arith.weighted_order_bound

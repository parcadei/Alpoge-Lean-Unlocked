import P.PolynomialSizeBounds_M30886
import P.FinProdMemWeightFiltrationMul_M49770
import P.ConstantDepthWeightFiltrationMono_M29971
import P.MemBinaryPadicWeightFiltrationOfLe_M70218

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

structure Data_1 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (witt_vector_ring p)
  num : β → MvPolynomial α (witt_vector_ring p)
  ρ : κ → MvPolynomial α (witt_vector_ring p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  cast_index_pos : 0 < n
  deriv_variable_eq_neg_sum : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  cube_le : c ^ 3 ≤ k'
  denominator_bound_1 : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  total_degree_le : ∀ i, (ρ i).totalDegree ≤ N
  parameter_bounds : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  denominator_ne_zero_3 : sum_coordinate_data p (padic_matrix_set_transform p) n (β := β) den ≠ 0
  T : AnalyticCoordinateData (padic_matrix_set_transform p) n (α ⊕ β) →ₗ[padic_matrix_set_transform p] AnalyticCoordinateData (padic_matrix_set_transform p) n (α ⊕ β)
  le_map_matrix_of_local_hom : ∀ F A, T (pull p (padic_matrix_set_transform p) n .inl F * A) = pull p (padic_matrix_set_transform p) n .inl F * T A
  T_one : T 1 = sum_coordinate_data p (padic_matrix_set_transform p) n (β := β) den ^ n
  transcendental_inverse_valuation_criterion : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω δ →
    T A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  mem_associated_submodule : ∀ (b : ℕ) A, 1 ≤ b → A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b → flag_vanishing_condition p (padic_matrix_set_transform p) n den num A →
    sum_coordinate_data p (padic_matrix_set_transform p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      associated_submodule_2 p (padic_matrix_set_transform p) n b (rel p (padic_matrix_set_transform p) n den num) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (b + n * N * b : ℕ)
  cartier_image_condition_1 : polynomial_elimination_condition_8 p (padic_matrix_set_transform p) n
  witt_evaluation_submodule_laws : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : polynomial_coefficient_bound_8

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

def padic_coordinate_data : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α := (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α)

def mapped_polynomial_witt_lift : WittCoordinateLift p α D.Field := fun a =>
  WittVector.map (algebraMap (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field) (exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p) a)

def witt_lift : WittVector p D.Field := Ring.inverse (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift D.den)

def exi_109 : WittCoordinateLift p (α ⊕ β) D.Field := Sum.elim D.mapped_polynomial_witt_lift fun l => D.witt_lift * witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.num l)

def eval_padic_coordinates : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β) →ₐ[padic_matrix_set_transform p] D.Field := ev (padic_matrix_set_transform p) _ D.exi_109

def is_unit_of_specialized_block_matrix (b : ℝ) : Submodule (padic_matrix_set_transform p) D.Field := witt_evaluation_submodule p (padic_matrix_set_transform p) D.n (fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) b

def witt_constraint_polynomials : Submodule (padic_matrix_set_transform p) D.Field := witt_coordinate_span_1 p (padic_matrix_set_transform p) D.n D.k fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.ρ i)

def ValuedSpanningFamily (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.is_unit_of_specialized_block_matrix D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β), P ∈ weight_filtration_1 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_filtration_1 p _ _ 1 D.k ∧ R ∈ weight_filtration_1 p _ _ 1 D.k ∧
      q ∈ Submodule.span (padic_matrix_set_transform p) {D.eval_padic_coordinates P} * D.is_unit_of_specialized_block_matrix D.k ⊔ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k ∧
      D.eval_padic_coordinates (P - left_coordinate_data p (padic_matrix_set_transform p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k

def cubic_splitting_height_estimate : WittCoordinateLift p (Option (β ⊕ κ)) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) (graph_equations D.den D.num D.ρ i)

def exists_alg_closed_valuation_extension (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def exists_polynomial_gl_curve_of_nilpotent (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def exp_bound_of_based_comparison (j : ℕ) : Submodule (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) :=
  weighted_poly_filtration p D.n D.k' (graph_equations D.den D.num D.ρ) D.exists_alg_closed_valuation_extension D.exists_polynomial_gl_curve_of_nilpotent D.τ D.bound j

def analytic_coordinate_submodule : Submodule (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) := associated_submodule_2 p (padic_matrix_set_transform p) D.n D.k' D.cubic_splitting_height_estimate

def relation_term_substitution : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α →ₐ[padic_matrix_set_transform p] AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool) := pull p (padic_matrix_set_transform p) D.n fun a => .inl (.inl a)

def extend_boolean_coordinates_1 : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β) →ₐ[padic_matrix_set_transform p] AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool) := pull p (padic_matrix_set_transform p) D.n .inl

def eq_pairing_of_step_bounds : ℕ := (D.N + 2) * (D.k + 1)

def polynomial_list_entry (a : ℕ) : ℕ := D.eq_pairing_of_step_bounds * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len

def length_height_power_bound : ℕ := 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len)

def auxiliary_substitution_3 : ℕ := D.n * D.length_height_power_bound

def submodule_growth_condition (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) ^ ((D.H + 2) ^ a) * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry a), ∀ Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * y →
    D.relation_term_substitution Q ∈ (D.exp_bound_of_based_comparison (3 * a) ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ)

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

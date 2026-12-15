import P.PolynomialSizeBounds_M30886
import P.MemBinaryPadicWeightFiltrationOfLe_M92991
import P.ExistsUniformGrowthExponent_M67765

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
  transcendental_inverse_valuation_criterion : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω δ →
    T A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  mem_associated_submodule : ∀ (b : ℕ) A, 1 ≤ b → A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b → flag_vanishing_condition p (padic_matrix_set_transform p) n den num A →
    sum_coordinate_data p (padic_matrix_set_transform p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      associated_submodule_2 p (padic_matrix_set_transform p) n b (rel p (padic_matrix_set_transform p) n den num) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (b + n * N * b : ℕ)
  cartier_image_condition_1 : polynomial_elimination_condition_8 p (padic_matrix_set_transform p) n
  witt_evaluation_submodule_laws : w_arith.V.SeparatingFormFamily.polynomial_elimination_condition_70
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : polynomial_coefficient_bound_8

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

def padic_coordinate_data : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α := (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α)

def mapped_polynomial_witt_lift : WittCoordinateLift p α D.Field := fun a =>
  WittVector.map (algebraMap (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field) (exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p) a)

def witt_lift : WittVector p D.Field := Ring.inverse (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift D.den)

def exi_109 : WittCoordinateLift p (α ⊕ β) D.Field := Sum.elim D.mapped_polynomial_witt_lift fun l =>
    D.witt_lift * witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.num l)

def eval_padic_coordinates : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β) →ₐ[padic_matrix_set_transform p] D.Field := ev (padic_matrix_set_transform p) _ D.exi_109

def is_unit_of_specialized_block_matrix (b : ℝ) : Submodule (padic_matrix_set_transform p) D.Field :=
  witt_evaluation_submodule p (padic_matrix_set_transform p) D.n (fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) b

def witt_constraint_polynomials : Submodule (padic_matrix_set_transform p) D.Field :=
  witt_coordinate_span_1 p (padic_matrix_set_transform p) D.n D.k fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.ρ i)

def ValuedSpanningFamily (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.is_unit_of_specialized_block_matrix D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β), P ∈ weight_filtration_1 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_filtration_1 p _ _ 1 D.k ∧
        R ∈ weight_filtration_1 p _ _ 1 D.k ∧
      q ∈ Submodule.span (padic_matrix_set_transform p) {D.eval_padic_coordinates P} * D.is_unit_of_specialized_block_matrix D.k ⊔ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k ∧
      D.eval_padic_coordinates (P - left_coordinate_data p (padic_matrix_set_transform p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k

def cubic_splitting_height_estimate : WittCoordinateLift p (Option (β ⊕ κ)) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) (graph_equations D.den D.num D.ρ i)

def exists_alg_closed_valuation_extension (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def exists_polynomial_gl_curve_of_nilpotent (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def exp_bound_of_based_comparison (j : ℕ) : Submodule (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) :=
  weighted_poly_filtration p D.n D.k' (graph_equations D.den D.num D.ρ) D.exists_alg_closed_valuation_extension D.exists_polynomial_gl_curve_of_nilpotent D.τ D.bound j

def analytic_coordinate_submodule : Submodule (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) := associated_submodule_2 p (padic_matrix_set_transform p) D.n D.k' D.cubic_splitting_height_estimate

def relation_term_substitution : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α →ₐ[padic_matrix_set_transform p] AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (padic_matrix_set_transform p) D.n fun a => .inl (.inl a)

def extend_boolean_coordinates_1 : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β) →ₐ[padic_matrix_set_transform p] AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (padic_matrix_set_transform p) D.n .inl

def eq_pairing_of_step_bounds : ℕ := (D.N + 2) * (D.k + 1)

def polynomial_list_entry (a : ℕ) : ℕ := D.eq_pairing_of_step_bounds * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.eq_pairing_of_step_bounds *
    (D.H + 2) ^ D.len

def length_height_power_bound : ℕ := 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len)

def auxiliary_substitution_3 : ℕ := D.n * D.length_height_power_bound

def submodule_growth_condition (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) ^ ((D.H + 2) ^ a) * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry a), ∀ Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * y →
    D.relation_term_substitution Q ∈ (D.exp_bound_of_based_comparison (3 * a) ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ)

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace MultiplicativeMajorantFamily

theorem substitution_degree_and_growth_bound (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_loc_110 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have h_le_3732 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_le_1065 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_le_6222 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_le_6222 (Nat.le_mul_of_pos_right _ h_le_3732)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_le_1065) h_loc_110
    _ = (s * h) ^ 10 := by ring

end MultiplicativeMajorantFamily

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

theorem four_le_weight_parameter : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.deriv_variable_eq_neg_sum]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem four_mul_square_le : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.four_le_weight_parameter
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.cube_le

theorem degree_expression_le_cutoff :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.deriv_variable_eq_neg_sum]
  exact MultiplicativeMajorantFamily.substitution_degree_and_growth_bound D.N D.n D.k D.t D.H D.len

theorem indexed_polynomial_succ_le {a : ℕ} (ha : a < D.len) :
    D.polynomial_list_entry (a + 1) + D.eq_pairing_of_step_bounds * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.polynomial_list_entry a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold polynomial_list_entry
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem indexed_degree_le_bound {a : ℕ} (ha : a ≤ D.len) :
    D.polynomial_list_entry a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.length_height_power_bound := by
  have hk : (D.N + 1) * D.k ≤ D.eq_pairing_of_step_bounds := by unfold eq_pairing_of_step_bounds; nlinarith
  unfold polynomial_list_entry length_height_power_bound
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.eq_pairing_of_step_bounds * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.eq_pairing_of_step_bounds * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len +
          D.eq_pairing_of_step_bounds * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.eq_pairing_of_step_bounds ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.eq_pairing_of_step_bounds * (D.H + 2) ^ (D.len + 1) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := by ring

theorem indexed_polynomial_growth_lower_bound : (D.H + 2) ^ D.len * D.k ≤ D.polynomial_list_entry D.len := by
  have hk : D.k ≤ D.eq_pairing_of_step_bounds := by unfold eq_pairing_of_step_bounds; nlinarith
  unfold polynomial_list_entry
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.eq_pairing_of_step_bounds]
  exact Nat.mul_le_mul_left _ hk

theorem step_le_polynomial_degree_bound {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.eq_pairing_of_step_bounds ≤
    D.length_height_power_bound := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold length_height_power_bound
  calc (D.H + 2) ^ (a + 1) * D.eq_pairing_of_step_bounds ≤ (D.H + 2) ^ (2 * D.len) * D.eq_pairing_of_step_bounds :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.eq_pairing_of_step_bounds) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := by ring

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

private theorem generic_point_restricts_to_witt_lift : D.exi_109 ∘ Sum.inl = D.mapped_polynomial_witt_lift := rfl

private theorem witt_coordinate_eval_eq_algebra_map (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) :
    ev (padic_matrix_set_transform p) (fun _ : α => D.n) D.mapped_polynomial_witt_lift F = algebraMap _ D.Field F := by
  have h : ev (padic_matrix_set_transform p) (fun _ : α => D.n) D.mapped_polynomial_witt_lift =
      IsScalarTower.toAlgHom (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_variable, IsScalarTower.coe_toAlgHom', mapped_polynomial_witt_lift, WittVector.map_coeff]
    simp [exists_universal_support_polynomial, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem universal_support_polynomial_estimate (P : MvPolynomial α (witt_vector_ring p)) :
    witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift P =
      WittVector.map (algebraMap (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field)
          (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) P) := by
  rw [witt_vector_mv_polynomial_eval, witt_vector_mv_polynomial_eval, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pull_left_eq_sum_coordinate_data : pull p (padic_matrix_set_transform p) D.n .inl D.padic_coordinate_data = sum_coordinate_data p (padic_matrix_set_transform p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (w_arith.V.is_adapted_family.WittBaseChange.witt_eval_substitution (p := p) (K := padic_matrix_set_transform p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [padic_coordinate_data, map_pow, sum_coordinate_data, witt_vector_mv_polynomial_eval, witt_vector_mv_polynomial_eval, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem generic_denominator_constant_coeff_ne_zero : (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (D.exi_109 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [generic_point_restricts_to_witt_lift, universal_support_polynomial_estimate, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.denominator_ne_zero_3 ?_
  rw [← pull_left_eq_sum_coordinate_data, padic_coordinate_data, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem witt_denominator_mul_lift_eq_one : witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift D.den * D.witt_lift = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.generic_denominator_constant_coeff_ne_zero)

theorem padic_numerator_evaluation (l : β) :
    witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (D.exi_109 ∘ .inl) D.den * D.exi_109 (.inr l) =
        witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (D.exi_109 ∘ .inl) (D.num l) := by
  rw [generic_point_restricts_to_witt_lift, show D.exi_109 (.inr l) =
      D.witt_lift * witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.num l) from rfl,
    ← mul_assoc, witt_denominator_mul_lift_eq_one, one_mul]

theorem gen_pull_succ (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) : D.eval_padic_coordinates (pull p (padic_matrix_set_transform p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [eval_padic_coordinates, (D.cartier_image_condition_1 Sum.inl Sum.inl_injective).2.2.1, generic_point_restricts_to_witt_lift, witt_coordinate_eval_eq_algebra_map]

theorem padic_evaluation_injective : Function.Injective (ev (padic_matrix_set_transform p) (fun _ : α => D.n) (D.exi_109 ∘ .inl)) := by
  intro F G h
  rw [generic_point_restricts_to_witt_lift, witt_coordinate_eval_eq_algebra_map, witt_coordinate_eval_eq_algebra_map] at h
  exact IsFractionRing.injective _ _ h

theorem exists_valued_spanning_family (h : admissible_sequence_family p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field, D.ValuedSpanningFamily 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.exi_109 D.witt_lift D.witt_denominator_mul_lift_eq_one fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

private theorem extend_boolean_coordinates_pull (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) : D.extend_boolean_coordinates_1 (pull p (padic_matrix_set_transform p) D.n .inl F) =
    D.relation_term_substitution F := by
  have h1 : pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (padic_matrix_set_transform p) _ (fun s => exists_universal_support_polynomial p (fun _ : α ⊕ β => D.n) (padic_matrix_set_transform p) (Sum.inl s)) F := rfl
  rw [extend_boolean_coordinates_1, relation_term_substitution, h1, w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_rename_ev]
  simp only [w_arith.V.is_adapted_family.WittBaseChange.map_support_polynomial]
  rfl

private theorem mapped_relation_evaluation (l : β) :
    WittVector.map (pull p (padic_matrix_set_transform p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (padic_matrix_set_transform p) D.n D.den D.num l) = D.cubic_splitting_height_estimate (some (.inl l)) := by
  simp only [rel, cubic_splitting_height_estimate, graph_equations, witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    w_arith.V.is_adapted_family.WittBaseChange.witt_eval_substitution,
        w_arith.V.is_adapted_family.WittBaseChange.map_support_polynomial, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_loc_1268 : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)}
    {Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α} (hA : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b) (hQ : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b)
    (h : algebraMap _ D.Field D.padic_coordinate_data ^ e * D.eval_padic_coordinates A = algebraMap _ D.Field Q) :
    D.relation_term_substitution D.padic_coordinate_data ^ (e + D.n * (2 * b - 1)) * D.extend_boolean_coordinates_1 (D.T A) -
      D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b)) * D.relation_term_substitution Q ∈
        D.analytic_coordinate_submodule * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨h_le_1636, hpd⟩ : ∃ h_le_1636, pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) D.padic_coordinate_data = h_le_1636 := ⟨_, rfl⟩
  have h_loc_15222 : sum_coordinate_data p (padic_matrix_set_transform p) D.n (β := β) D.den = h_le_1636 := D.pull_left_eq_sum_coordinate_data.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = h_le_1636 ^ e * A - pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have h_loc_6259 : ev (padic_matrix_set_transform p) _ D.exi_109 A' = 0 := by
    change D.eval_padic_coordinates A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.gen_pull_succ, D.gen_pull_succ, h, sub_self]
  have h_mem_816 : flag_vanishing_condition p (padic_matrix_set_transform p) D.n D.den D.num A' :=
    D.tangent_finrank_eq_trdeg_of_adjoin_eq_top p (padic_matrix_set_transform p) α β D.Field D.n D.den D.num D.exi_109 A' D.cast_index_pos D.padic_evaluation_injective
        D.generic_denominator_constant_coeff_ne_zero
      D.padic_numerator_evaluation h_loc_6259
  have h_gt_5 := D.cartier_image_condition_1 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_loc_9844 : pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b :=
    h_gt_5.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have ten_101 : h_le_1636 ^ e ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (e * D.N : ℕ) := by
    have := pow_mem_weight_filtration_4 (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.sum_coordinate_of_degree_le (β := β) D.cast_index_pos D.denominator_bound_1) e
    rw [h_loc_15222] at this
    simpa [Nat.cast_mul] using this
  have h_mem_181 : A' ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ten_101 hA) ?_)
      (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le h_loc_9844 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.mem_associated_submodule (2 * b) A' (by omega) h_mem_181 h_mem_816
  rw [h_loc_15222] at hT
  have h_loc_16018 : D.T A' = h_le_1636 ^ e * D.T A - pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_1636 ^ D.n := by
    have h_loc_3705 : D.T (pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_1636 ^ D.n := by
      rw [← mul_one (pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q), D.le_map_matrix_of_local_hom, D.T_one, mul_one, h_loc_15222]
    rw [hA', map_sub, h_loc_3705, ← hpd, ← map_pow, D.le_map_matrix_of_local_hom]
  have hlo_102 : h_le_1636 ^ (e + D.n * (2 * b - 1)) * D.T A - h_le_1636 ^ (D.n * (2 * b)) * pull p (padic_matrix_set_transform p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      h_le_1636 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_loc_16018, h2]
    ring
  have h_loc_13536 : (associated_submodule_2 p (padic_matrix_set_transform p) D.n (2 * b) (rel p (padic_matrix_set_transform p) D.n D.den D.num)).map
      D.extend_boolean_coordinates_1.toLinearMap ≤ D.analytic_coordinate_submodule :=
    ((D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.cubic_splitting_height_estimate (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.mapped_relation_evaluation l]).trans (w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.witt_associated_submodule_mono h_loc_1268 _)
  have exists_weighted_homogeneous_monic_relation : ∀ c : ℝ, (weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c).map D.extend_boolean_coordinates_1.toLinearMap ≤ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.extend_boolean_coordinates_1.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hlo_102] at h1
  have h2 := mul_le_mul' h_loc_13536 (exists_weighted_homogeneous_monic_relation _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.extend_boolean_coordinates_pull,
    D.extend_boolean_coordinates_pull] at h2
  exact h2

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

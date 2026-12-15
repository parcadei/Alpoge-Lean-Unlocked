import P.MemBinaryWeightFiltrationOfLe_M65028
import P.ExistsFiniteBihomogeneousRelations_M23041
import P.GenPullSucc_M62736

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

private theorem exists_analytic_coordinate_data {r w : D.Field} (hr : r ∈ D.witt_constraint_polynomials)
    (hw : w ∈ D.is_unit_of_specialized_block_matrix D.length_height_power_bound) :
    ∃ Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * (r * w) ∧
      D.relation_term_substitution Q ∈ (D.exp_bound_of_based_comparison 0 ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.length_height_power_bound ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.length_height_power_bound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound := by
      calc (D.n * D.N + 1) * D.length_height_power_bound = 1 * ((D.n * D.N + 1) * D.length_height_power_bound) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.length_height_power_bound) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.degree_expression_le_cutoff)
  have h_le_515 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.length_height_power_bound := by
      have hw : D.k ≤ D.eq_pairing_of_step_bounds := by
        unfold eq_pairing_of_step_bounds
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold length_height_power_bound
      calc D.k ≤ D.eq_pairing_of_step_bounds := hw
        _ ≤ 2 * D.eq_pairing_of_step_bounds := by omega
        _ ≤ 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.length_height_power_bound ≤ (D.n * D.N + 1) * D.length_height_power_bound := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.cube_le)))
  obtain ⟨Z, -, h_loc_12931, int_109⟩ := D.exists_integral_polynomial_relation hr h_le_515
  obtain ⟨O, hO, h_loc_11557⟩ := D.coordinate_transition_compatible hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, h_loc_12931, h_loc_11557, auxiliary_substitution_3]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right int_109) ?_
  have h_loc_12522 : D.relation_term_substitution O ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((D.n * D.N + 1) * D.length_height_power_bound : ℕ) :=
    ((D.cartier_image_condition_1 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le h_loc_12522 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem submodule_growth_zero (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) : D.submodule_growth_condition 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry 0) ≤ D.is_unit_of_specialized_block_matrix D.length_height_power_bound :=
    D.matrix_subspace_mono (by
      exact_mod_cast Nat.le_of_add_right_le (D.indexed_degree_le_bound (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * y ∧
      D.relation_term_substitution Q' ∈ (D.exp_bound_of_based_comparison 0 ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.exists_analytic_coordinate_data hr (hle hw)) ?_
    rintro x z ⟨h_loc_10924, hx, hQx⟩ ⟨eq_zero_of_quadratic_nonpos, hz, hQz⟩
    exact ⟨h_loc_10924 + eq_zero_of_quadratic_nonpos, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

import P.DegreeExpressionLeCutoff_M67783

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace polynomial_interpolation_condition
open w_arith.V.is_adapted_family.WittBaseChange w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

variable {p : ℕ} [Fact p.Prime]

theorem eval_mem_witt_filtration {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (padic_matrix_set_transform p)) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) F ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mem_weight_filtration_of_total_degree (p := p) (K := padic_matrix_set_transform p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem padic_ghost_map_relation {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (witt_vector_ring p)) :
    (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p (fun _ : α => n) (padic_matrix_set_transform p)) P).coeff 0 ^ p ^ (n - 1) =
      disjoint_average_norm_dist_bounds p (fun _ : α => n) (padic_matrix_set_transform p) (map (witt_ghost_component_1 (padic_matrix_set_transform p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_rename (p := p) (K := padic_matrix_set_transform p) m (id : α → α) P
  rw [rename_id, ghost_component_eq_coeff_zero_pow] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem padic_transform_bounds {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (witt_vector_ring p))
    (num : β → MvPolynomial α (witt_vector_ring p)) (ρ : κ → MvPolynomial α (witt_vector_ring p)) :
    disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p) (X (.inr true)) -
            (1 + disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p) (X (.inr false)) *
              disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p)
                (rename (Sum.inl ∘ Sum.inl) (map (witt_ghost_component_1 (padic_matrix_set_transform p) (n - 1)) den))) ∈
      associated_submodule_2 p (padic_matrix_set_transform p) n k (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : (α ⊕ β) ⊕ Bool => n) (padic_matrix_set_transform p))
        (graph_equations den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_relation_mem_submodule (p := p) (K := padic_matrix_set_transform p) m k hk (graph_equations den num ρ) (fun _ => id) none
  simp only [graph_equations, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have h_loc_1896 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * h_loc_1896 + B * h2

end polynomial_interpolation_condition

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

open w_arith.V.is_adapted_family.WittBaseChange w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound polynomial_interpolation_condition in
theorem weight_filtration_substitution_1 {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c) (h_mem_510 : B ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) D.τ D.c)
    (h : D.relation_term_substitution D.padic_coordinate_data ^ E * B ∈ (D.exp_bound_of_based_comparison j ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 K) :
    B ∈ D.exp_bound_of_based_comparison (j + 1) := by
  classical
  have hlo_110 := D.four_le_weight_parameter
  have h_loc_24255 := D.four_mul_square_le
  have h_le_2560 : D.N + 1 ≤ D.c := by
    have h0 := D.degree_expression_le_cutoff
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.cast_index_pos
  have val_151 : 1 ≤ D.k' := by nlinarith
  have h_loc_15479 : (4 : ℝ) ≤ D.c := by exact_mod_cast hlo_110
  have h_loc_15818 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast h_loc_24255
  have h_loc_3017 : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have h_loc_5254 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have h_loc_19003 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast h_le_2560
  have h_loc_1940 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have lie_103 : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set general_linear_norm_condition := disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p) (X (.inr true)) with h_mem_1589
  set norm_bound_operator_action := disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, general_linear_norm_condition ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - general_linear_norm_condition ^ g) ^ i with hC
  have h_loc_20842 : D.relation_term_substitution D.padic_coordinate_data = disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p)
      (rename (Sum.inl ∘ Sum.inl) (map (witt_ghost_component_1 (padic_matrix_set_transform p) (D.n - 1)) D.den)) := by
    rw [relation_term_substitution, padic_coordinate_data, padic_ghost_map_relation hn]
    exact (D.cartier_image_condition_1 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : general_linear_norm_condition - (1 + norm_bound_operator_action * D.relation_term_substitution D.padic_coordinate_data) ∈ D.analytic_coordinate_submodule := by
    rw [h_loc_20842]
    exact padic_transform_bounds hn val_151 D.den D.num D.ρ
  have hX1 : ∀ l, disjoint_average_norm_dist_bounds p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 := fun l => by
    simpa using eval_mem_witt_filtration (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (padic_matrix_set_transform p))
  have hDN : D.relation_term_substitution D.padic_coordinate_data ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.N := by
    rw [h_loc_20842]
    refine constant_depth_weight_filtration_mono_1 ?_ (eval_mem_witt_filtration hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((bivariate_total_degree_map_le _ D.den).trans D.denominator_bound_1)
  have hUg : general_linear_norm_condition ^ g ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g := by
    simpa using pow_mem_weight_filtration_4 (hX1 (.inr true)) g
  have h_mem_2392 : S ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => constant_depth_weight_filtration_mono_1 ?_ (pow_mem_weight_filtration_4 (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have h_mem_990 : C ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (E * g) := by
    have hY : 1 - general_linear_norm_condition ^ g ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g := sub_mem (one_mem_weight_filtration_zero_1 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => constant_depth_weight_filtration_mono_1 ?_ (pow_mem_weight_filtration_4 hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - general_linear_norm_condition ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c :=
    sub_mem (one_mem_weight_filtration_zero_1 (by positivity)) (constant_depth_weight_filtration_mono_1 (by linarith) (hX1 _))
  have h_mem_1693 : -norm_bound_operator_action * D.relation_term_substitution D.padic_coordinate_data ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c :=
    constant_depth_weight_filtration_mono_1 (by linarith) (mul_mem_weight_filtration_add_2 (neg_mem (hX1 (.inr false))) hDN)
  have h_loc_23712 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - general_linear_norm_condition) * S = 1 - general_linear_norm_condition ^ g := by
    have := geom_sum_mul general_linear_norm_condition g
    linear_combination (-1 : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - general_linear_norm_condition ^ g) ^ E = general_linear_norm_condition ^ g * C := by
    have := geom_sum_mul (1 - general_linear_norm_condition ^ g) E
    rw [← hC] at this
    linear_combination this
  have mat_106 : D.exists_alg_closed_valuation_extension j = .inr true := by simp [exists_alg_closed_valuation_extension, hj]
  have hex : D.exists_polynomial_gl_curve_of_nilpotent j = D.c + 1 := by simp [exists_polynomial_gl_curve_of_nilpotent, hj]
  have noe_100 : D.bound j = D.c := by simp [bound, hj]
  unfold exp_bound_of_based_comparison weighted_poly_filtration
  refine w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.weight_filtration_estimate_1 (constant_depth_weight_filtration_mono_1 ?_ hB) (by rw [noe_100]; exact h_mem_510) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (X (D.exists_alg_closed_valuation_extension j)) ^ D.exists_polynomial_gl_curve_of_nilpotent j} ⊔ D.analytic_coordinate_submodule ⊔ D.exp_bound_of_based_comparison j) *
    weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k'
  rw [mat_106, hex, split B S C general_linear_norm_condition (-norm_bound_operator_action) (D.relation_term_substitution D.padic_coordinate_data) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mul_mem_mul_weight_filtration h (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_2392 E) (pow_mem_weight_filtration_4 (neg_mem (hX1 (.inr false))) E))
    refine mem_mul_weight_filtration_mono_1 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [h_loc_23712]
    nlinarith
  ·
    have hxy : (1 - general_linear_norm_condition) - -norm_bound_operator_action * D.relation_term_substitution D.padic_coordinate_data ∈ D.analytic_coordinate_submodule := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mul_mem_mul_weight_filtration (pow_sub_pow_mem_weight_filtration (by positivity) h1U h_mem_1693 hxy E) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_2392 E) hB)
    refine mem_mul_weight_filtration_mono_1 (le_sup_right.trans le_sup_left) ?_ h3
    rw [h_loc_23712]
    nlinarith
  ·
    have hCB := mul_mem_weight_filtration_add_2 h_mem_990 hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (constant_depth_weight_filtration_mono_1 ?_ hCB)
    rw [h_loc_23712]
    nlinarith

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

import P.MvPolynomialSystemCondition_M49028

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace indexed_coordinate_family_condition

theorem mem_weight_filtration_mono_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end indexed_coordinate_family_condition

theorem polynomial_criterion_of_prime_field (h₁ : mv_polynomial_system_condition) (h₂ : polynomial_dependence_condition) (h₃ : mv_polynomial_system_condition_2) (h₄ : polynomial_ideal_product_bound)
    (h₅ : ev_rename_polynomial_variables) (h₆ : polynomial_system_degree_condition) (h₇ : polynomial_system_coefficient_condition) : polynomial_system_specialization_condition := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl : ι → level_index_type ι s) with hψ
  have h_le_515 : k ≤ k' := by omega
  have hd : (weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    have := (h₂ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k' :=
    hd.trans (indexed_coordinate_family_condition.mem_weight_filtration_mono_2 p _ _ _ (by exact_mod_cast h_le_515))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (extend_polynomial_family ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) := fun i =>
    h₇ p ι (level_index_type ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) κ (level_index_1 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (extend_polynomial_family ρ u m i))
    h_le_515 hr
  have is_unit_of_matrix_base_change := h₁ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) κ (level_index_1 κ s) Unit n k k' s ψ _ _ τ (level_weight_1 τ) γ
    (fun j => γ j / 2) (fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j)
    (fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (sequence_windows u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ weighted_poly_filtration p n k' (extend_polynomial_family ρ u m) (sequence_windows u s) g (level_weight_1 τ) (fun j => γ j / 2) s :=
      is_unit_of_matrix_base_change (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) n Sum.inl τ (level_weight_1 τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [level_weight_1]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j) = disjoint_average_norm_dist_bounds p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : sequence_windows u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [sequence_windows, hj]
    rw [hb]
    refine h₄ p (level_index_type ι s) (level_index_1 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [extend_polynomial_family]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

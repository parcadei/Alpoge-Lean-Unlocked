import P.MappedPolynomialMemWittRelationSpan_M63488

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

theorem mem_weight_filtration_mono_1 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) (h : γ ≤ γ') : Q ∈ weight_filtration_1 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem invariant_polynomial_relation (h_le_6544 : complexity_le_parameter_bound) (hR : mapped_polynomial_mem_witt_relation_span) (h_arg_13439 : mv_polynomial_expansion) (h_finite_128 : witt_coordinate_lift_weight_bounds) (h_le_1210 : polynomial_family_condition_7)
    (hS1 : polynomial_weight_filtration_estimate) (h_lt_325 : polynomial_factorization_condition) (hSt : witt_span_weight_filtration_condition) (h_loc_12608 : coefficient_mem_weight_filtration_condition) (h_le_3895 : bounded_polynomial_subspace_membership) (h_loc_189 : univariate_reduction_condition) : number_field_polynomial_condition_17 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := h_le_6544 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_loc_16015⟩ := hC p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (r ^ 2) (by omega) (by omega)
  refine ⟨shifted_coordinate_degree d κ δ, block_coordinate_index_2 d κ, ?_⟩
  rw [← h_loc_189 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r κ δ h]
  exact h_le_3895 p d r m k (pow_mul_unit_identity d r s l m κ / 2) τ (recursive_weight_bound d r s l m κ τ) (bilinear_mem_span_of_mem_span d s l m κ)
    (fun j => disjoint_average_norm_dist_bounds p (presentation_degree d r m) _ (auxiliary_coefficient_polynomial_1 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) d r h κ δ j)) hd (by omega)
    (hS1 h_le_6544 hR h_arg_13439 h_finite_128 h_le_1210 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_loc_16015 τ hτ)
    (fun j hj => hSt hR h_arg_13439 h_lt_325 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨mem_weight_filtration_mono_1 (h_loc_12608 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (h_loc_12608 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end w_arith.A

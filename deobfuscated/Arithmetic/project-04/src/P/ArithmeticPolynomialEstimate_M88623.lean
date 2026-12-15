module
public import P.WittDenominatorNeZero_M49419

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family
open w_arith.V (eval_nested_mv_polynomial)

theorem arithmetic_polynomial_estimate_4 : arithmetic_polynomial_bound_47 := by
  intro hSA h_loc_21661 h_loc_6413 h_mem_1776 d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s h_loc_3605 F _ _ c x p _ ϕ height_bound_prod exists_weighted_homogeneous_monic_relation h_monic_17 hrange hτ hs
    h_loc_5765 h0 hj h_loc_13536 => ?_⟩
  have h_loc_24996 : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2))
      (auxiliary_relation_polynomial (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => exists_universal_support_polynomial p (fun _ : parameter_index_type α β μ × Fin d => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (l, q.2))
        (auxiliary_relation_polynomial (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, h_loc_6413.1, h_loc_6413.2, funext fun l => h_loc_6413.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [h_loc_24996] at h_loc_13536
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (PrimeLocalAnalysis.padic_matrix_set_transform p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s h_loc_3605 exists_weighted_homogeneous_monic_relation h_monic_17 hrange hτ hs h_loc_5765 h0 hj
    (fun q => ϕ q.2 (x q.1)) h_loc_13536
  by_contra h_loc_9963
  refine h_loc_21661 F d p ϕ _ height_bound_prod h_loc_9963 i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← h_mem_1776]
  exact hi

end w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples

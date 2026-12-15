import P.DerivationEmbeddingFamily_M68903
import P.ArithmeticAction_M94544

namespace int_106.EffectiveFaltings_1

open CategoryTheory AlgebraicGeometry MonObj Filter Int_102 Algebra.TensorProduct
open scoped TensorProduct
variable {M : Equ_100} [NumberField M] {A : Abe_100 M} (C : AnalyticLocalSection A.X.hom) {C₀ : AnalyticLocalSection A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = map_aeval_eq_zero_of_ker_le ε ≫ C₀.ι) {o : C₀.R →ₐ[M] Alg_100} (h1 : SubmoduleLimitModel C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M Alg_100 (ε a))
include hε h2

theorem exists_projective_data : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, padic_embedding_condition_3 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', SubmoduleLimitModel C P w → SubmoduleLimitModel C P' w' → PadicPointProximity C.x e r w w' → ∃ u, SubmoduleLimitModel C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := aeval_sub_eq_sum_mul C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((padic_product_map_estimate C.x C.gen f).eve_100 (padic_embedding_condition_3.all fun l => padic_product_map_estimate C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection => ?_⟩
  have h5 := (h.1 r tendsto_inv_pow_at_top_zero _ _ _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).2.1
  obtain ⟨u, abv_100, h7⟩ := h4 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, abv_100, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r tendsto_inv_pow_at_top_zero _ _ _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem exists_quotient_limit_model : padic_embedding_condition_3 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', SubmoduleLimitModel C P w → SubmoduleLimitModel C P' w' →
    PadicPointProximity C.x e r w w' → ∃ u, SubmoduleLimitModel C₀ (P / P') u ∧ PadicPointProximity C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := exists_projective_data C hε h2
  refine (h3.eve_100 ((padic_embedding_condition_3.all fun l => padic_product_map_estimate C.x C.gen (H l)).eve_100
    (padic_embedding_condition_3.all fun l => padic_embedding_norm_le_one (ε (C₀.x l))))).mono fun p _ e h r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨u', abv_100, h7⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P P w w shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero)
  obtain rfl := h1.plane_interpolation_bound (div_self' P ▸ abv_100)
  have h_loc_9582 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have scaled_product_le_scaled_sq := (h.2.1 l r tendsto_inv_pow_at_top_zero _ _ _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).2.1
    have connected_invariant_open_comparison : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [norm_eq_of_sub_lt (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, connected_invariant_open_comparison,
      _root_.mul_one] at scaled_product_le_scaled_sq
  have h_loc_102 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using lev_100 ((h_loc_9582 l).trans r1.le) (h_loc_102 l), h_loc_102, h_loc_9582⟩

omit C in
theorem padic_coordinate_difference_bound : padic_embedding_condition_3 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, SubmoduleLimitModel C₀ P w →
    SubmoduleLimitModel C₀ P' w' → SubmoduleLimitModel C₀ (P / P') u → PadicPointProximity C₀.x e r w o → PadicPointProximity C₀.x e r w' o →
    PadicPointProximity C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := exists_projective_data C₀ hε h2
  refine (h3.eve_100 (padic_embedding_condition_3.all fun l => padic_product_map_estimate C₀.x C₀.gen (H l))).mono
    fun p _ e h r tendsto_inv_pow_at_top_zero r1 P P' w w' u shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 (scaled_product_le_scaled_sq.trans connected_invariant_open_comparison.symm)
  obtain ⟨_, evr_100, blm_100⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P 1 w o shifted_commutator_sandwich_eq_zero h1 scaled_product_le_scaled_sq
  obtain ⟨_, c1, c2⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P' 1 w' o mul_106 h1 connected_invariant_open_comparison
  obtain ⟨_, d1, d2⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P' P' w' w' mul_106 mul_106 (connected_invariant_open_comparison.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero)
  obtain rfl := ad_mul_vec_eq_inclusion_mul_ad_mul_projection.plane_interpolation_bound a1
  obtain rfl := shifted_commutator_sandwich_eq_zero.plane_interpolation_bound (div_one P ▸ evr_100)
  obtain rfl := mul_106.plane_interpolation_bound (div_one P' ▸ c1)
  obtain rfl := h1.plane_interpolation_bound (div_self' P' ▸ d1)
  have s1 := (h.2 l r tendsto_inv_pow_at_top_zero _ _ _ _ scaled_product_le_scaled_sq connected_invariant_open_comparison).2.2
  have s2 := (h.2 l r tendsto_inv_pow_at_top_zero _ _ _ _ connected_invariant_open_comparison connected_invariant_open_comparison).2.2
  convert functional_sub_le_of_replacement (lev_100 (functional_sub_le_of_replacement (functional_sub_le_of_replacement s1 s2) (mul_le' (card_orthogonal_set_le.sub l) (a2 l).1))
    (mul_le' (scaled_product_le_scaled_sq.sub l) (blm_100 l).1)) (mul_le' (connected_invariant_open_comparison.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (blm_100 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem prime_to_p_torsion_near_identity : padic_embedding_condition_3 fun p _ e => ∀ Q u, SubmoduleLimitModel C₀ Q u → ∀ r < 1, PadicPointProximity C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((exists_quotient_limit_model C₀ hε h1 h2).eve_100 (padic_coordinate_difference_bound hε h1 h2)).mono
    fun p hp e h Q u shifted_commutator_sandwich_eq_zero r₀ r1 mul_106 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (mul_106.sub l).trans_lt r1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : PadicPointProximity C₀.x e r u o := ⟨mul_106.left, mul_106.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, SubmoduleLimitModel C₀ (Q⁻¹ ^ n) v ∧ PadicPointProximity C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero, fun l => by simpa using mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', evr_100, blm_100⟩ := h.1 r tendsto_inv_pow_at_top_zero r2 _ _ _ _ a1 shifted_commutator_sandwich_eq_zero (a2.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], blm_100, fun l => ?_⟩
      convert lev_100 (h.2 r tendsto_inv_pow_at_top_zero r2 _ _ _ _ _ a1 shifted_commutator_sandwich_eq_zero evr_100 a2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection blm_100 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.plane_interpolation_bound a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (norm_nat_cast_lt_one_iff_dvd.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact shifted_commutator_sandwich_eq_zero.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.sub l)))

omit C hε h1 h2 in
theorem exists_formally_smooth_localization : eventual_padic_abelian_variety_condition := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := exists_affine_ratio_cover A.X.hom
  obtain ⟨j₀, ε, hε⟩ := exists_chart_factorization C hC
  obtain ⟨o, h1, h2⟩ := exists_submodule_limit_model_1 hε
  obtain ⟨m, hm⟩ := ((exists_integrally_bounded_chart_model C hC).eve_100 ((padic_embedding_condition_3.all fun j => exists_quotient_limit_model (C j) hε h1 h2).eve_100
    (prime_to_p_torsion_near_identity hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := shifted_commutator_sandwich_eq_zero P
  obtain ⟨w', evr_100, blm_100⟩ := a1.arithmeticAction_1 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [blm_100] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := mul_106 j _ (norm_nonneg _) c2 _ _ _ _ evr_100 a1
    ⟨fun l => by simpa using lev_100 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (PrimeSpectrumGeometry.translated_frame_iff_transcendental ⟨ψ, hψ⟩).2 (div_eq_one.1 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end int_106.EffectiveFaltings_1

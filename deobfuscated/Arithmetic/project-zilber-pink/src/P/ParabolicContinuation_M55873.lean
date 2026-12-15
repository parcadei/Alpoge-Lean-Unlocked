import P.ExistsIntermediateFieldWithIndepGenera_M57783
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

theorem parabolic_continuation (cn : cocharacter_continuation_condition) (exists_subst_hom_preserving_constant : parabolic_automorphism_condition) (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (eg : split_invariant_frame_condition) : differential_height_valuation_extension := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, transfer_definable_iff_from_distinguished_model, g_of_lefschetz_and_symmetric_operators⟩ := id G
  obtain ⟨w, u⟩ := g_of_lefschetz_and_symmetric_operators.pow_dvd_of_mem_sup_span
  have h1 : ∀ f ∈ m.B V ⊥, lie_index_condition m V f → ∀ y, m.WittCoordinateLift V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := exists_common_valuation_denominator h
    exact trdeg_of_independent_coordinate_polynomials G a (T.ev y : T.R →+* ℂ) V (eval_mem_of_generators_mem h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      ext_apply_inclusion (T.ρ g).toRingEquiv f ▸ (comap_valuation_lt_one_iff_3 w _ _).1 (n _ (u.exi_108 o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, padic_matrix_polynomial_condition V Δ x f → lie_index_condition m V f := fun f a v w u =>
    trdeg_of_independent_coordinate_polynomials G a T.ι w (u.int (m.sum_smul_div_pow_mem.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => padic_polynomial_condition_action v (le o') η o t r
  refine ⟨h2, fun cp r Δ' reindex_sigma_of_admissible f a f' a' compatible_lift_of_unit_eval v => ?_⟩
  obtain ⟨I, τ, k⟩ := (weighted_polynomial_degree T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, valuation_relation_condition m V y I τ → m.cartier_image_condition Alg_100 y → CompatibleRingLift V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      lie_index_condition m V f := fun f a compatible_lift_of_unit_eval η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (weighted_polynomial_degree T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← rho_mul_apply]
      exact (aeval_preserves_congruence exists_subst_hom_preserving_constant G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[Alg_100] T.R)) (fun f => (k.2.2.1 _).trans (eval_action ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (compatible_lift_of_unit_eval _ _ _ k' fun i => eval_action (γ * η) x _ ▸ exists_intermediate_field_with_indep_generators r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.eval_smul_transform η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp transfer_definable_iff_from_distinguished_model g_of_lefschetz_and_symmetric_operators cp A l.1 l.2.1 e w w' u u' _
      (m.sum_smul_div_pow_mem.2 ⟨fx _ (Finset.mem_singleton_self _), (m.sum_smul_div_pow_mem.1 b).2⟩) s) _ (((K η o).1.2 _).2 (mem_of_iterate_smul_relation K h o' r))
  have := Subgroup.fintypeOfIndexNeZero reindex_sigma_of_admissible
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine submatrix_rows_mul_1 V ?_ (prod_mem fun q _ => eval_mem_of_generators_mem (mem_of_iterate_smul_relation K h o r) (b q))
    rw [eval_action, T.adjoint_commutator_estimate, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := weighted_irreducibility_prod w this
  rw [map_mul, map_mul T.ι] at e
  exact (valuation_lt_one_or_of_mul w e).imp (h3 f a (fun y I τ k r => (compatible_lift_of_unit_eval y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (compatible_lift_of_unit_eval y I τ k r).2) _ q.out.2)

end finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1

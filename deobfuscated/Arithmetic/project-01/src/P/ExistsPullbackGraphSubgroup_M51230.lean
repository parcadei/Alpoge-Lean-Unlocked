import P.RationalBoxApproximation_M48317
import P.IsTranscendenceBasisSumElim_M42163
import P.ContDiffAtComplexLinearApply_M11127
set_option autoImplicit false

theorem CanonicalHeights_1.P.exists_pullback_graph_subgroup (prod_map_permuted_ratio : CanonicalHeights_1.intermediate_field_valuation_condition_22) (hul : CanonicalHeights_1.house_bound_condition) (sub : CanonicalHeights_1.parabolic_automorphism_condition) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) (first_factor_relation_of_product : CanonicalHeights_1.prime_arithmetic_condition) : CanonicalHeights_1.graded_vanishing_filtration_bound_1 := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' h_loc_19482 Γ eventually_one_le_weighted_norm_sq f' den exists_unimodular_congr_lower_bound_of_diag
  obtain ⟨Λ₂, finite_index_system_data, H₂, bs, auxiliary_polynomial_substitution_1, hp⟩ := prod_map_permuted_ratio g I G e Λ u H ϑ x f g' I G e Λ' u' H' h_loc_19482 _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = CanonicalHeights_1.coefficient_bound_of_algebraic_independence Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, definable_coordinate_bounds, hU⟩ := hul _ _ e Λ₂ finite_index_system_data bs _ H₂ _ Δ auxiliary_polynomial_substitution_1
  obtain ⟨L', h_arg_4542⟩ := (first_factor_relation_of_product I G x L s eventually_one_le_weighted_norm_sq).1
  obtain ⟨Y, hY⟩ := (vanishing_of_monomial_relations _ _ _ L' h_arg_4542).1 Δ
  obtain ⟨b, hb⟩ := CanonicalHeights_1.P.Mie_100.is_transcendence_basis_sum_elim Λ f.base.exists_kernel_vector_or_bounded_multiplier.1 f.base.exists_kernel_vector_or_bounded_multiplier.2
  obtain ⟨b', hb'⟩ := CanonicalHeights_1.P.Mie_100.is_transcendence_basis_sum_elim Λ' f'.base.exists_kernel_vector_or_bounded_multiplier.1 f'.base.exists_kernel_vector_or_bounded_multiplier.2
  exact CanonicalHeights_1.P.RationalProjection.lattice_product_comparison b hb b' hb' f.base.exists_theta_mem_mul_with_smul_identity f'.base.exists_theta_mem_mul_with_smul_identity f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => exists_unimodular_congr_lower_bound_of_diag c ((congrArg (CanonicalHeights_1.is_algebraic_of_mem_adjoin_1 (CanonicalHeights_1.indexed_univariate_polynomial x s)) hΔ).le (hY.le q))) U n0 definable_coordinate_bounds (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.aeval_mem_span_of_quotient_span f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)

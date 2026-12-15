import P.FormalPointLift_M42851
import P.TendstoOfFlatValuationTransfer_M91826
import P.LieWeightGenerator_M65558
import P.ExistsComplementaryRankMinor_M17305
import P.FgAdjoinAndIsTranscendenceBasis_M62870
import P.ExistsResidueSpecialization_M38003
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open indexed_polynomial_row.EventuallyRingHom

theorem number_field_subextension_condition_holds_1 : exists_eventually_eq_of_polynomial_relations := PolynomialContinuity_4.differentiable_family_approximation

theorem polynomial_of_analytic_comparison : tripotent_decomposition_of_adjoint_approximation := fun d J => IntegralFieldPolynomials.support_card_le_degree_pow_1 (fun _ _ _ fixed_subfield z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 fixed_subfield,
  transform_submodule_eq fixed_subfield z h _ (.inl rfl), transform_submodule_eq fixed_subfield z h _ (.inr rfl)⟩) d J fun _ => support_card_and_exponents_le le_rfl

theorem number_field_of_subfield_condition : number_field_extension_condition_19 := fun n => by
  obtain ⟨c, h⟩ := lie_weight_generator n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := satisfies_local_ideal_condition.height_bound_of_embedding_conjugacy (fun L _ _ => exists_complex_automorphism_between_embeddings) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, r1, r2, fun p v => add_le_mul_add_div p v.ν v.σ v.nonarchimedean_sum_le_one_mul v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end finite_scale_index.PadicLieComparison

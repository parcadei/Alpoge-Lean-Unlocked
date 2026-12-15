import P.ExistsFiniteEvalExpansion_M19701
import P.FgAdjoinAndIsTranscendenceBasis_M12484
import P.MapBinarySpecialization_M57909
import P.CoordinatePowMemOfHomogeneousSystem_M56868

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open ValuedSubspaces.bombieri_lang_height_hypothesis SaturatedSiegelFamilyData in
theorem intermediate_field_condition_holds_9 : intermediate_field_condition_12 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ exh_100
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.exists_weighted_extension hB
  have hd : SmallRangeSequence E n d := (hF b₀).adm
  obtain ⟨⟨hlo_200, -⟩, hH⟩ := o.exists_linear_derivation_matrix L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : AbsoluteValueExtensionPoint L t) (V : ValuationSubring K), ValuedFieldExtensions_5.PolynomialTraceRealization b.1 V →
      ValuedFieldExtensions_5.PolynomialTraceRealization b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ V, hom_100 ((1 / N : ℚ) • le_iterate_succ_of_le_cube t K E d) V ^ N = hom_100 (le_iterate_succ_of_le_cube t K E d) V := fun V => by
    rw [← vanishing_bound_nsmul, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, hom_100 (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := exists_common_valuation_max V (algebraMap F K) d fun i => i.g.2
    rw [h2, general_position_iff.1 (comap_valuation_sup_transfer o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = exists_injective_matrix_extension d _ →
      exists_combined_theta_data d _ ^ 3 * exists_ring_maps_with_nilpotent_images t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      hom_100 (le_iterate_succ_of_le_cube t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := exists_common_valuation_max V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := exists_common_valuation_max V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, abv_100⟩ := exists_common_valuation_max V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 abv_100
    rw [exists_combined_theta_data, exists_ring_maps_with_nilpotent_images, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      comap_valuation_eq_iff_image_valuation_eq] at heq
    have growth_coordinate_locus : hom_100 (extension_set_of_finset t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← vanishing_bound_nsmul, extension_set_of_finset, smul_smul, general_position_iff.1 (comap_valuation_sup_transfer o.gen V E.l (fun q => q) hlo_200 h3.symm), ← abv_100, ← vanishing_bound_eq_valuation,
        ← vanishing_bound_nsmul, ← vanishing_bound_sub]
      norm_num
    have n1 := vanishing_bound_ne_zero (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have power_growth_estimate_of_le_pow := vanishing_bound_ne_zero (exi_113 K t) V
    rw [top, h2] at n1
    rw [vanishing_bound_eq_valuation, abv_100] at power_growth_estimate_of_le_pow
    refine eq_of_pow_eq_pow three_ne_zero ?_
    rw [le_iterate_succ_of_le_cube, vanishing_bound_sub, vanishing_bound_add, top, h2, continuous_dbar_norm_sq_sum, ← general_position_iff.1 (comap_valuation_sup_transfer o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, growth_coordinate_locus]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : GermExpressionBound F ρ →+ GermExpressionBound K s := (weighted_integral_identity.germ_linear_substitution π).toAddMonoidHom.comp (map_germ_expressions F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := base_change_smul_up (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (weighted_integral_identity.germ_linear_substitution π) this).trans (weighted_integral_identity.germ_substitution_up π e)
  refine ⟨vanishing_iff_exists_bounded_section.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (eval_sum_smul_basis d).image (π *ᵥ ·), (integral_and_residue_independent d).image T, (integral_and_residue_independent d').image T,
    d.image fun i => algebraMap F K i.φ, hν, exh_100, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.transcendence_basis_specialization_step.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).exists_integral_tuple_of_valuation_bound _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.hermitian_pairing_eq_twice_norm_sq)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).exists_integral_tuple_of_valuation_bound _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := exists_witt_coefficients_of_support_bound (extension_set_of_finset t K E) V
    have shifted_commutator_sandwich_eq_zero := key V u x h1 h2
    have fueter_polya_count : GeneralPosition_1 (continuous_dbar_norm_sq_sum K d) V (algebraMap F K u) := comap_valuation_sup_transfer o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      general_position_iff.2 (eq_of_pow_eq_pow hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, vanishing_bound_neg, inv_pow, exists_uniform_valuation_bound_of_is_algebraic]
      exact eq_inv_of_mul_eq_one_right shifted_commutator_sandwich_eq_zero
    · rw [le_iterate_succ_of_le_cube, vanishing_bound_sub, vanishing_bound_add, div_mul_eq_mul_div, div_eq_one_iff_eq (vanishing_bound_ne_zero _ _), top] at shifted_commutator_sandwich_eq_zero
      rw [integral_and_residue_independent, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, general_position_iff.1 fueter_polya_count, general_position_iff.1 hθ, shifted_commutator_sandwich_eq_zero]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, valuation_map_smul]) (fun _ => rfl)
        (fun g => (weighted_integral_identity.lie_representation_substitution π hκ _).trans (map_binary_specialization E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [exists_small_principal_multiple]; exact Submodule.subset_span (by simpa using hg)) (by rw [exists_small_principal_multiple, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [det_linear_evaluations_eq_det_mul_det, hA]⟩
  · refine uniform_extension_mono (o.valuation_extension_data L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (exists_injective_matrix_extension d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact general_position_iff.2 (eq_of_pow_eq_pow hN.ne' (by rw [exists_uniform_valuation_bound_of_is_algebraic]; simpa using this.symm))

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

import P.ExistsCurveWithoutFrobeniusLift_M16388
import P.IntegralFamilyOverFractionField_M26559
import P.FiniteMonomialFamilyBound_M12349
import P.TranscendentalReciprocalCoprime_M10293
import P.ExistsAuxiliaryScale_M38327

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.invariant_family_cardinality_condition

open SmoothCurve_1 Polynomial IntermediateField NumberField DynamicalSetting_1 EquivariantVectorCovectorFamily
open EquivariantVectorCovectorFamily.valuation_support_condition_holds (rational_valuation_subring is_unit_two_of_odd_char five_not_is_unit valuation_subring_ne_top squarefree_of_map_of_unit_coeff)

theorem done (g : ConePolynomialSystem.ValuationGrowthHypotheses) (has_deriv_at_linear_exp_action : IntermediateFieldIndependence_2.TranscendentalPlaceData.valuation_extension_compatibility_1) (hb : SlopeComparisonHypotheses) (hj : witt_homogeneous_certificate.exists_derivation_intertwining_aeval)
    (hr : witt_homogeneous_certificate.polynomial_map_family_condition) (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) (hs : witt_homogeneous_certificate.number_field_height_condition) : exists_curve_without_frobenius_lift := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    number_field_abs_condition_holds_2 hb (A.map rational_valuation_subring.subtype) mapped_polynomial_a_separable.squarefree (by rw [polynomial_a_monic.natDegree_map, auxiliary_degree_eq_eight])
  have eventually_distance_bound_of_rationality : IsCoprime A.reverse A.reverse.derivative := reverse_a_eq_b ▸ polynomial_b_coprime_derivative
  have h_loc_9025 : IsUnit (A.coeff 8) := coeff_octic_eight ▸ isUnit_one
  have sq := squarefree_of_map_of_unit_coeff _ 8 h_loc_9025 mapped_polynomial_a_separable.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal rational_valuation_subring ^ 2 := by
    rw [constant_coeff_eq, show (25 : rational_valuation_subring) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow five_not_is_unit 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg rational_valuation_subring.subtype (constant_coeff_eq ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := transcendental_reciprocal_coprime hb (geometric_valuation_extension hr hc hs) hc two_pos hK hd.1
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x y A is_unit_two_of_odd_char hd sq ⟨8, h_loc_9025⟩ aeval_unramified_of_derivations_eq_zero)
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x⁻¹ (y / x ^ 4) A.reverse is_unit_two_of_odd_char
      (reverse_map_of_injective (f := rational_valuation_subring.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree eventually_distance_bound_of_rationality)
      ⟨0, by rw [reverse_a_eq_b, constant_coeff_eq_one_1]; exact isUnit_one⟩ (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality)) eventually_distance_bound_of_rationality
    (squarefree_unramified_lifting hj valued_subfield_property_2 is_unit_two_of_odd_char hd sq aeval_unramified_of_derivations_eq_zero variable_mem_neg_weight a0 a1 coeff_octic_one) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (integral_family_over_fraction_field k c h.1 h.2).trans (integral_family_over_fraction_field k d h'.1 h'.2).symm
  obtain ⟨l, count_le_succ_height_mul_pi, hl⟩ := CoprimeTripleSequence.exists_auxiliary_scale g.place
  replace count_le_succ_height_mul_pi : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) count_le_succ_height_mul_pi two_ne_zero
  have h3 := three_le_minpoly_criterion hb C K e hK _ hli hreg
  have h0 : ¬exists_integral_model_at_level C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConePolynomialSystem.scheme_property_of_intermediate_field_1 g.scheme_absolute_value_data ℚ C
    obtain ⟨K', _, _, _, _, j, P, transcendence_basis_specialization_step, gen, -, -, rat⟩ :=
      ConePolynomialSystem.intermediate_field_degree_condition_holds g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, map_parameter_polynomial]
      simp [map_ofNat]
    have top : adjoin base_field {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (transcendence_basis_specialization_step.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin base_field {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin base_field {ι _, ι y} (by simp)
        · exact subset_adjoin base_field {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.has_100.continuous_polynomial_eq base_field K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap base_field K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := IntermediateFieldIndependence_2.IsCurveFunctionField.group_scheme_of_fiber_conditions (k := base_field) (F := K')
      have h2 : adjoin base_field {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have reindex_sum_matrix : P.cartier_image_condition ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact plane_height_interpolation g.has_100 has_deriv_at_linear_exp_action g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 reindex_sum_matrix count_le_succ_height_mul_pi
      (ConePolynomialSystem.scheme_condition_holds_2 g.has_100 g.scheme_absolute_value_data g.place_condition_1 g.exists_curve_derivation_bound g.finite_valuation_condition_41 ℚ K' C j transcendence_basis_specialization_step n P _ l 0 (by omega) rat reindex_sum_matrix h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.scheme_valuation_property_1 ℚ C _ (hl ▸ valuation_subring_ne_top) h)⟩

end w_arith.ValuedFieldExtensions_5.invariant_family_cardinality_condition

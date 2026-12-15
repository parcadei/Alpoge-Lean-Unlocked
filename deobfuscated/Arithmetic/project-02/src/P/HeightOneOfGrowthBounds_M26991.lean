import P.TranscendentalReciprocalCoprime_M47736
import P.FiniteMonomialFamilyBound_M49083

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open SmoothCurve_1 Polynomial IntermediateField NumberField DynamicalSetting_1 EquivariantVectorCovectorFamily PolynomialIdeal IsLocalRing
open EquivariantVectorCovectorFamily.valuation_support_condition_holds (rational_valuation_subring is_unit_two_of_odd_char is_unit_of_five_not_dvd five_not_is_unit squarefree_of_map_of_unit_coeff)

theorem height_one_of_growth_bounds (g : ConePolynomialSystem.ValuationGrowthHypotheses) (has_deriv_at_linear_exp_action : IntermediateFieldIndependence_2.TranscendentalPlaceData.valuation_extension_compatibility_1) (hb : SlopeComparisonHypotheses) (hj : witt_homogeneous_certificate.exists_derivation_intertwining_aeval)
    (hr : witt_homogeneous_certificate.polynomial_map_family_condition) (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) (hs : witt_homogeneous_certificate.number_field_height_condition) : exists_curve_with_reciprocal_threshold := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, differential_generating_system_2, differential_generating_system⟩ := octic_coefficients (c : rational_valuation_subring)
  have a1 : (c : rational_valuation_subring) ∈ maximalIdeal rational_valuation_subring ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow five_not_is_unit m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : rational_valuation_subring) ^ 3) ^ 2) := .mul (by simpa using is_unit_of_five_not_dvd 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : rational_valuation_subring.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : rational_valuation_subring)).map rational_valuation_subring.subtype) := by
    rw [map_parameter_polynomial]
    exact (separable_of_unit (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map rational_valuation_subring.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_abs_condition_holds_2 hb _ sep (by rw [map_parameter_polynomial, auxiliary_degree_eq_eight])
  have : CharZero K := algebraRat.charZero K
  have frame_residual : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have eventually_distance_bound_of_rationality := polynomial_b_coprime_derivative u
  have h_loc_9025 : IsUnit ((A (c : rational_valuation_subring)).coeff 8) := differential_generating_system_2 ▸ isUnit_one
  have sq := squarefree_of_map_of_unit_coeff _ 8 h_loc_9025 sep
  rw [reverse_map_of_injective (f := rational_valuation_subring.subtype) Subtype.val_injective, reverse_a_eq_b] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := wit_100.transcendental_reciprocal_coprime hb (geometric_valuation_extension hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero frame_residual)
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x y _ is_unit_two_of_odd_char hd sq ⟨8, h_loc_9025⟩ (aeval_unramified_of_derivations_eq_zero u))
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x⁻¹ (y / x ^ 4) _ is_unit_two_of_odd_char hdr (Separable.squarefree eventually_distance_bound_of_rationality)
      ⟨0, differential_generating_system ▸ isUnit_one⟩ (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality)) eventually_distance_bound_of_rationality
    (wit_100.squarefree_unramified_lifting (n := m) hj valued_subfield_property_2 is_unit_two_of_odd_char hd sq (aeval_unramified_of_derivations_eq_zero u)
      (.inr ⟨variable_mem_neg_weight u, fun h => q0 (by rw [← com_109, h, map_zero]), by rwa [com_109], shifted_commutator_sandwich_eq_zero⟩))
    (wit_100.squarefree_unramified_lifting hj valued_subfield_property_2 is_unit_two_of_odd_char hdr (Separable.squarefree eventually_distance_bound_of_rationality) (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality) (.inl rfl))
    (by rwa [com_109]) shifted_commutator_sandwich_eq_zero fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (integral_family_over_fraction_field u k a h.1 h.2).trans (integral_family_over_fraction_field u k d h'.1 h'.2).symm
  obtain ⟨l, count_le_succ_height_mul_pi, hl⟩ := CoprimeTripleSequence.exists_auxiliary_scale g.place
  have h3 := three_le_minpoly_criterion hb C K e hK _ hli hreg
  have h0 : ¬exists_integral_model_at_level C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConePolynomialSystem.scheme_property_of_intermediate_field_1 g.scheme_absolute_value_data ℚ C
    obtain ⟨K', _, _, _, _, j, P, transcendence_basis_specialization_step, gen, -, -, rat⟩ :=
      ConePolynomialSystem.intermediate_field_degree_condition_holds g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, map_parameter_polynomial, map_natCast]
      simp [A]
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
    obtain ⟨D, hD⟩ := g.has_100.continuous_polynomial_eq base_field K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap base_field K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := IntermediateFieldIndependence_2.IsCurveFunctionField.group_scheme_of_fiber_conditions (k := base_field) (F := K')
      have h2 : adjoin base_field {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have reindex_sum_matrix : P.cartier_image_condition ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact plane_height_interpolation g.has_100 has_deriv_at_linear_exp_action g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr frame_residual) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 reindex_sum_matrix count_le_succ_height_mul_pi
      (ConePolynomialSystem.scheme_condition_holds_2 g.has_100 g.scheme_absolute_value_data g.place_condition_1 g.exists_curve_derivation_bound g.finite_valuation_condition_41 ℚ K' C j transcendence_basis_specialization_step n P _ l 0 (by omega) rat reindex_sum_matrix h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end w_arith.ValuedFieldExtensions_5.wit_100

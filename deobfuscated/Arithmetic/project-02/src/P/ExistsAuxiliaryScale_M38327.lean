import P.DedekindArithmeticCondition_M68982
import P.InertiaActionOfFiniteOrder_M03287
import P.Core_M87030
import P.Core_M11301

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.CoprimeTripleSequence

open SmoothCurve_1 Polynomial IntermediateField NumberField DynamicalSetting_1 EquivariantVectorCovectorFamily EquivariantVectorCovectorFamily.valuation_support_condition_holds

theorem exists_auxiliary_scale (pl : valued_extension_condition.AbsoluteValueExtensionLaws) :
    ∃ l : FinitePlace ℚ, l 5 < 1 ∧ rational_valuation_subring = (l.maximalIdeal.valuation ℚ).valuationSubring := by
  obtain ⟨l, hl⟩ : ∃ l : FinitePlace ℚ, l ((5 : ℕ) : ℚ) ≠ 1 := by
    by_contra! h
    have := ((pl.plain ℚ).2.2.2.2 5 (by norm_num)).2
    simp only [h, Real.log_one, finsum_zero, Module.finrank_self, Nat.cast_one, one_mul] at this
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℕ))]
  have h1 : l ((5 : ℕ) : ℚ) < 1 := hl.lt_of_le (IsNonarchimedean.apply_natCast_le_one (f := fun x => l x) (by simp)
    (map_one l) fun a b => FinitePlace.add_le l a b)
  refine ⟨l, h1, ?_⟩
  rw [← l.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem,
    ← l.maximalIdeal.valuation_lt_one_iff_mem (K := ℚ)] at h1
  generalize l.maximalIdeal.valuation ℚ = w at h1
  replace h1 : w 5 < 1 := h1
  have int (n : ℤ) : w n ≤ 1 := intCast_mem w.valuationSubring n
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun q hq => ?_) fun h => ?_
  · obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj integer_height_one_prime.asIdeal.primeCompl (⟨q, hq⟩ : rational_valuation_subring)
    replace e : q * s = a := by simpa using congrArg rational_valuation_subring.subtype e
    obtain ⟨c, d, h⟩ : IsCoprime 5 s := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible.coprime_iff_not_dvd.mpr
      (by simpa [Ideal.primeCompl, prime_ideal_eq_span_five, Ideal.mem_span_singleton] using hs)
    have h2 : w (1 - c * 5) = 1 :=
      w.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (int c)).trans_lt h1)
    have h3 : q * (1 - c * 5) = (d * a : ℤ) := by
      have : (c * 5 + d * s : ℚ) = 1 := by exact_mod_cast h
      push_cast
      linear_combination d * e - q * this
    have h4 := int (d * a)
    rwa [← h3, map_mul, h2, mul_one] at h4
  · have : w 5⁻¹ ≤ 1 := (h.ge (ValuationSubring.mem_top _) : (5⁻¹ : ℚ) ∈ w.valuationSubring)
    rw [map_inv₀, inv_le_one_iff₀] at this
    exact h1.not_ge (this.resolve_left (by simp))

theorem done (g : ConePolynomialSystem.ValuationGrowthHypotheses) (has_deriv_at_linear_exp_action : IntermediateFieldIndependence_2.TranscendentalPlaceData.valuation_extension_compatibility_1) (hb : SlopeComparisonHypotheses) (hj : witt_homogeneous_certificate.exists_derivation_intertwining_aeval)
    (hr : witt_homogeneous_certificate.polynomial_map_family_condition) (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) (hs : witt_homogeneous_certificate.number_field_height_condition) : dedekind_arithmetic_condition_54 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    number_field_abs_condition_holds_2 hb (A.map rational_valuation_subring.subtype) mapped_polynomial_a_separable.squarefree (by rw [polynomial_a_monic.natDegree_map, auxiliary_degree_eq_eight])
  have eventually_distance_bound_of_rationality : IsCoprime A.reverse A.reverse.derivative := reverse_a_eq_b ▸ polynomial_b_coprime_derivative
  have h_loc_9025 : IsUnit (A.coeff 8) := coeff_octic_eight ▸ isUnit_one
  obtain ⟨C, 𝒳, h_arg_4185, t, i, ⟨e⟩, hiff⟩ := valuation_extension_condition_holds_11 hb (geometric_valuation_extension hr hc hs) (polynomial_property_of_valuation hc) ℚ K rational_valuation_subring x A A.reverse hK hd.1
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x y A is_unit_two_of_odd_char hd (squarefree_of_map_of_unit_coeff _ 8 h_loc_9025 mapped_polynomial_a_separable.squarefree)
      ⟨8, h_loc_9025⟩ aeval_unramified_of_derivations_eq_zero)
    (valuation_extension_result hj valued_subfield_property_2 ℚ K rational_valuation_subring x⁻¹ (y / x ^ 4) A.reverse is_unit_two_of_odd_char
      (reverse_map_of_injective (f := rational_valuation_subring.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree eventually_distance_bound_of_rationality)
      ⟨0, by rw [reverse_a_eq_b, constant_coeff_eq_one_1]; exact isUnit_one⟩ (formally_unramified_derivative_quotient _ eventually_distance_bound_of_rationality)) eventually_distance_bound_of_rationality
  obtain ⟨l, count_le_succ_height_mul_pi, hl⟩ := exists_auxiliary_scale g.place
  have h3 := three_le_minpoly_criterion hb C K e hK _ hli hreg
  have h0 : ¬exists_integral_model_at_level C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := ConePolynomialSystem.scheme_property_of_intermediate_field_1 g.scheme_absolute_value_data ℚ C
    obtain ⟨K', _, _, _, _, j, P, transcendence_basis_specialization_step, gen, -, -, rat⟩ :=
      ConePolynomialSystem.intermediate_field_degree_condition_holds g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 5 * ι x ^ 6 - ι x ^ 2 + 5 := by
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
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 5 * c ^ 6 - c ^ 2 + 5) two_pos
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
  refine ⟨C, l.maximalIdeal, h3, hl ▸ ⟨𝒳, h_arg_4185, t, i, (hiff 1).mpr fun k _ _ => ?_⟩, h0,
    fun h => h0 (g.scheme_valuation_property_1 ℚ C _ (hl ▸ valuation_subring_ne_top) h)⟩
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro c d ⟨c1, c2⟩ ⟨d1, d2⟩
  rw [integral_family_over_fraction_field k c c1 c2, integral_family_over_fraction_field k d d1 d2]

end w_arith.ValuedFieldExtensions_5.CoprimeTripleSequence

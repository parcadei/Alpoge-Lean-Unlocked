module
public import P.NumberFieldValuationCondition_M18195
public import P.SmoothLocalCoordinatesExist_M75612

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace dedekind_localization_condition
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra base_field F]

theorem section_bounds_of_valuation_extension {g : ℕ} (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (a' : L' →+* base_field) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap base_field F (a' c)) (hw' : s.UniformSectionFrameBounds a' w')
    (hG : IntegralValuationPresentation s.v v (ψ' ∘ T')) : valuation_extension_data_1 w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have exi_115 : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [exi_115, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end dedekind_localization_condition

open dedekind_localization_condition Polynomial in
theorem dedekind_localization_condition.frame_bound_of_local_estimate (hL : extension_with_controlled_valuation_range) : admissibility_core_hypothesis := by
  classical
  intro h_exists_155 h_arg_7840 h_loc_21587 L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, h_loc_19099, hψ, hS, com_102⟩ :=
    hL h_exists_155 h_loc_21587 L K F a ψ nonvanishing_on_closed_ball_of_frequently g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (h_arg_7840 L' a').2.1 s
  have h_loc_8922 : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using h_loc_8922
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have h_loc_10516 : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap base_field F (a' c) := fun c => congrArg (· c) h_loc_19099.1
  set O := (v.comap ψ').valuationSubring with h_arg_12537
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [h_arg_12537, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have h_loc_5482 := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : Dua_100 L' T' := ((h_exists_155 L' K' F a' ψ' h_loc_19099 g φ' T').1).2 (by rw [h_loc_10516]; exact hE.frame.basis)
  have h_loc_17349 : valuation_extension_data_1 w' T' O :=
    section_bounds_of_valuation_extension s v a' ψ' w' T' hsq hw' (by rw [h_loc_10516]; exact hE.pow_dvd_of_mem_sup_span)
  have h_loc_22425 : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := com_102 x
    refine ⟨c, (h_loc_5482.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, tan_101, tangent_size_one_of_height_axioms⟩ := hE.valuation_growth_of_transcendental (ψ' x) ((hO x).1 hx)
    have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, h_loc_10516]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [nonvanishing_on_closed_ball_of_frequently] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, nonvanishing_on_closed_ball_of_frequently] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← h_loc_5482.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← h_loc_5482.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', h_loc_12522, h_loc_84⟩ :=
    Neron_1.smooth_local_coordinates_exist L' K' g w' O T' hbasis.1 hbasis.2 h_loc_17349 h_loc_22425 hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, h_loc_19099, hψ, hw', h_loc_84, h_loc_10516, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, h_loc_12522]
  exact hO x

public theorem uniform_frame_bound : admissibility_core_hypothesis := dedekind_localization_condition.frame_bound_of_local_estimate dedekind_localization_condition.number_field_valuation_condition_90

end w_arith.AbelianHeights_1.Dual

import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

theorem chart_is_noetherian_ring {L K : Type} [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.exists_chart_for_parameter_fiber b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold ProjectiveImageCriterion.exists_chart_for_parameter_fiber
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem valuation_subring_is_noetherian_ring {L K : Type} [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.localRing_1 b q) : IsNoetherianRing O := by
  have := chart_is_noetherian_ring X b
  have hmem : ∀ y ∈ X.localRing_1 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have h_loc_84 : ∀ a ∈ X.exists_chart_for_parameter_fiber b, a ∈ O := fun a ha => hmem a (mem_local_ring_of_mem_ring q ha)
  let f : X.exists_chart_for_parameter_fiber b →+* O :=
    { toFun := fun a => ⟨a, h_loc_84 a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have polynomial_differentiation : (a : K) ∈ X.localRing_1 b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := polynomial_differentiation
    let c : X.exists_chart_for_parameter_fiber b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (inv_mem_local_ring hs)
    have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem_prime_2 hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem centered_valuation_holds : CenteredValuation := by
  intro L K _ _ _ X O ⟨eva_108, b, q, hO⟩
  have hmem : ∀ y ∈ X.localRing_1 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (mem_local_ring_of_mem_ring q ((X.exists_chart_for_parameter_fiber b).algebraMap_mem a)), ?_⟩
  have := valuation_subring_is_noetherian_ring X b q O hO
  have h_loc_7392 : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply eva_108
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have h_loc_6260 : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at h_loc_6260
    exact inv_ne_zero hx0 (congrArg Subtype.val h_loc_6260)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := h_loc_7392 }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hlo_136 := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h_ne_zero_1094 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h_loc_18114 : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, hlo_136]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨h_ne_zero_1094, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha h_loc_18114⟩⟩,
    fun a ha0 => ?_⟩
  · have h_mem_745 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, h_mem_745⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, h_mem_745⟩).2 ha
    rw [hlo_136, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with h_mem_745 | h_mem_745
    · have h_ne_zero_207 : (⟨a, h_mem_745⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_ne_zero_207 hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have h_ne_zero_207 : (⟨a⁻¹, h_mem_745⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_ne_zero_207 hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have wed_100 : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at wed_100
      rw [zpow_neg, zpow_natCast, ← wed_100, inv_inv]

end w_arith.ValuedFieldExtensions_1

module
public import P.ScaledVolumeFormIntegralExpansion_M67380
public import P.AlgebraMapMemAdjoin_M84555
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
open NumberField Neron_1 Dual has_class_group_bound

public theorem number_field_valuation_estimate_4 : scaled_volume_form_integral_expansion := by
  intro hF L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m O hcov h_loc_20689
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, height_linear_forms_le⟩ := hF.discriminant_and_growth_bounds L K F a ψ nonvanishing_on_closed_ball_of_frequently
  obtain ⟨L₁, hL₁, extension_size_le, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : Dua_100 L (fun j => (m.coord j : K)) := ((hF.dual_additive_lattice_condition L K g).1 m).1
  have hab : (algebraMap L₁ base_field).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (height_linear_forms_le L₁ a₁ (algebraMap L₁ base_field) hab).1
  obtain ⟨ψ', h_loc_19099, h_arg_14072, hrange⟩ := (height_linear_forms_le L₁ a₁ (algebraMap L₁ base_field) hab).2 K' hK'
  have hme_104 : c ∈ L₁ := extension_size_le (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have h_loc_9247 : ψ' (algebraMap L₁ K' ⟨c, hme_104⟩) = algebraMap base_field F c := by
    rw [← RingHom.comp_apply, h_loc_19099.1]; rfl
  have h_loc_10293 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_arg_14072]
  have h_mem_1343 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_arg_12149 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_arg_12149, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have h_mem_1786 : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have h_loc_7348 : ∀ q : base_field, algebraMap base_field F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((number_field_embedding_property a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => h_mem_1786 _ (h_loc_20689 l)
    have hφ : (algebraMap B F).comp φ = (algebraMap base_field F).comp (algebraMap L base_field) := by
      ext l; exact RingHom.congr_fun nonvanishing_on_closed_ball_of_frequently.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap base_field F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have h_loc_11974 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [h_loc_10293]
    exact ⟨fun h => mem_valuation_ring_of_map_mem ψ O B hB h, h_mem_1786 y⟩
  have h_loc_21050 : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, h_loc_19099.1]; exact h_loc_7348 _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have h_loc_18130 : (letI := a.toAlgebra; IsAlgebraic L (l : base_field)) := (number_field_embedding_property a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := h_loc_18130
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ base_field).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, h_arg_12149, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_mem_1343 S h_arg_12149 z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S h_arg_12149
  choose A' hA' h_loc_12833 using fun j => hpre _ (hmem j).1
  choose f' hf' h_loc_5425 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, hme_104⟩,
    n, A', f', hK', halg, h_loc_11974, h_loc_21050, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.dual_valued_subfield_condition L₁ K' base_field F (algebraMap L₁ base_field) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, hme_104⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_loc_19099.1).2 (number_field_embedding_property _)
    ⟨_, dual_tangent_family_map hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [gram_form_eq_quadratic_of_sum, neg_smul, neg_neg] at hsum
    rw [AffineFunctionFieldModel.base_change_volume_form, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, h_loc_9247, h_loc_10293, h_loc_12833]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => h_loc_10293 _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (h_loc_5425 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [gram_form_eq_quadratic_of_sum, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier

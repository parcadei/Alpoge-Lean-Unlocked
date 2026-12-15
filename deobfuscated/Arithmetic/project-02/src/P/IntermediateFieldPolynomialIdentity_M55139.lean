import P.ValMapRingHom_M80179
noncomputable section
namespace w_arith.EffectiveForm_1
open V.SchemeSetting_1 SearchHeights_1 Encodable PolynomialProduct

theorem intermediate_field_polynomial_identity : polynomial_elimination_condition_19 := by
  intro _T S L scale_dominates_family D Γ R hR
  obtain ⟨G, polynomial_atlas_data, scale_dominates_family⟩ := scale_dominates_family
  obtain ⟨W, mem_103, hL⟩ := L
  obtain ⟨B, coordinate_transform, mul_pair_indexed_matrix_apply, hB⟩ := mem_103
  have hT : scalar_family_condition (Γ.exists_exponential_counting_parameters fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).pullback_of_parameter_condition (Hom.exists_root_reflection_matrix (Γ.exists_exponential_counting_parameters fun _ => Unit)) fun _ => ()
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := hR _ (Hom.family_projection Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (SublatticeShiftAndTailConditions.bounded_sum_of_computable coordinate_transform).comp (polynomial_atlas_data.comp scaled_matrix_product_expansion), fun π x h_loc_18314 => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', hle_121, hO⟩ := scale_dominates_family.order ℕ (fun z => siegel_scale_estimate E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ siegel_scale_estimate E' (bound_of_adjoint_spectral_condition t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine siegel_scale_estimate_congr S fun i hi => ?_
    rcases h_loc_18471 : v i with _ | u | u
    · simp [w, h_loc_18471]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', h_loc_18471, h1, prepend_succ_index]
    · simp [w, h_loc_18471, prepend_zero_1]
  obtain ⟨p, hp, eva_108, h_mem_2233⟩ := hL E' x'
  have h_monic_25 : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (mul_pair_indexed_matrix_apply hle_121))
  obtain ⟨hfin, hcard⟩ := finite_zero_set_card_le S p x' eva_108
  rcases h_mem_2233 with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (bound_of_adjoint_spectral_condition t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans h_monic_25)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (bound_of_adjoint_spectral_condition t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using h_loc_18314.union (hfin.subset hsub).countable) not_countable_complex

end w_arith.EffectiveForm_1

import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module
open scoped NNReal

namespace FieldLinearCombinations

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem coordinate_dichotomy_eq {N : IterateUpperBound L t} {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def transport_iterate_bound (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : IterateUpperBound L t) : IterateUpperBound L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem mem_conjugate_iff {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : IterateUpperBound L t} {a : Ω} :
    a ∈ (transport_iterate_bound γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [transport_iterate_bound, IntermediateField.mem_map]

theorem finrank_conjugate_eq (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : IterateUpperBound L t) :
    finrank L⟮t⟯ (transport_iterate_bound γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem same_power_classes_iff_transport {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : IterateUpperBound L t} {c c' b b' : AbsoluteValueExtensionPoint L t}
    (hc : c.TranslatedFrame γ b) (hc' : c'.TranslatedFrame γ b') :
    AbsoluteValueExtensionPoint.SamePowerClasses (transport_iterate_bound γ N) c c' ↔ AbsoluteValueExtensionPoint.SamePowerClasses N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (mem_conjugate_iff.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := mem_conjugate_iff.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem coordinate_dichotomy_conjugate_eq {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : IterateUpperBound L t} {c b : AbsoluteValueExtensionPoint L t} (hc : c.TranslatedFrame γ b) :
    c.exists_adjoin_coeffs_of_valuation_cover (transport_iterate_bound γ N) = b.exists_adjoin_coeffs_of_valuation_cover N := by
  unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := mem_conjugate_iff.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, mem_conjugate_iff.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem differential_cover_transform {N : IterateUpperBound L t} {π : AbsoluteValueExtensionPoint L t → Place_1 L N.1} (hπ : place_projection_condition N π)
    (hpos : ∀ b : AbsoluteValueExtensionPoint L t, 0 < b.exists_adjoin_coeffs_of_valuation_cover N)
    (hfin : ∀ p : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p →
      ∃ s : Finset (AbsoluteValueExtensionPoint L t), ∀ b, p b ∨ ∃ b' ∈ s, AbsoluteValueExtensionPoint.SamePowerClasses N b b')
    {φ : AbsoluteValueExtensionPoint L t → ℝ} (hN : ∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N b b' → φ b = φ b')
    (h0 : uniform_extension_property fun b => φ b = 0) :
    ∃ Φ : Place_1 L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
  classical
  obtain ⟨hsurj, h_loc_19963, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : Place_1 L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).exists_adjoin_coeffs_of_valuation_cover N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((h_loc_19963 _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : AbsoluteValueExtensionPoint.SamePowerClasses N (Function.surjInv hsurj (π b)) b := (h_loc_19963 _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, coordinate_dichotomy_eq hS, div_mul_cancel₀ _ (hpos b).ne']

end FieldLinearCombinations

theorem valued_field_iteration_principle : valuation_invariance_condition := by
  intro _ _ hR hU h_le_3460 _ filtered_interpolant _ h_loc_2605 L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (FieldLinearCombinations.transport_iterate_bound γ N)
  obtain ⟨Φ, hΦ⟩ := FieldLinearCombinations.differential_cover_transform hπ (fun b => (hU L Ω t hb N b).1) (filtered_interpolant L Ω t hb N) hN h0
  have hsurj := hπ.1
  have h_loc_19963 := hπ.2.1
  have hlo_120 : ∀ b : AbsoluteValueExtensionPoint L t, ∃ c : AbsoluteValueExtensionPoint L t, c.TranslatedFrame γ b := by
    intro b
    obtain ⟨c, hc⟩ := h_le_3460 L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back h_loc_1268 using hlo_120
  let τ : Place_1 L N.1 → Place_1 L (FieldLinearCombinations.transport_iterate_bound γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.TranslatedFrame γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [FieldLinearCombinations.same_power_classes_iff_transport hc (h_loc_1268 _)]
    exact (h_loc_19963 _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (FieldLinearCombinations.same_power_classes_iff_transport (N := N) (h_loc_1268 _) (h_loc_1268 _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (h_loc_19963 _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have h_loc_12100 : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.exists_adjoin_coeffs_of_valuation_cover (FieldLinearCombinations.transport_iterate_bound γ N) := by
    funext c
    obtain ⟨b, hc⟩ := h_le_3460 L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, FieldLinearCombinations.coordinate_dichotomy_conjugate_eq hc]
  have h_loc_13356 : φ = fun b => Φ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := funext hΦ
  obtain ⟨hs1, hm1⟩ := h_loc_2605 L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, par_101⟩ := h_loc_2605 L Ω t hb N π hπ Φ
  refine ⟨by rw [h_loc_12100]; exact hs1, ?_⟩
  rw [h_loc_12100, hm1, h_loc_13356, par_101, FieldLinearCombinations.finrank_conjugate_eq,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end w_arith.IntermediateFieldIndependence_2

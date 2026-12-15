import P.CutOutInWeight_M09808
import P.SpanRangeEqBoth_M59269

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedLinearIndependence

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem automorphism_mem_of_galois_1 {N N' : IterateUpperBound L t} (hN : N.1 ≤ N'.1) (hG : IsGalois L⟮t⟯ N'.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {c : Ω} (hc : c ∈ N.1) : σ c ∈ N'.1 := by
  have := hG
  have h := AlgEquiv.restrictNormal_commutes σ N'.1 ⟨c, hN hc⟩
  simp only [IntermediateField.algebraMap_apply] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem automorphism_fixes_base_1 {N' : IterateUpperBound L t} (γ : Ω ≃ₐ[N'.1] Ω) {c : Ω} (hc : c ∈ N'.1) : γ c = c := by
  have h := γ.commutes ⟨c, hc⟩
  simpa using h

theorem extension_weight_congr {N N' : IterateUpperBound L t} (σ : Ω ≃ₐ[L⟮t⟯] Ω) (hN : N.1 ≤ N'.1)
    (hσ : ∀ c ∈ N.1, σ c ∈ N'.1) {b b' : AbsoluteValueExtensionPoint L t} (h : ∀ c ∈ N'.1, b'.1 c = b.1 c) :
    extension_weight_1 N σ b' = extension_weight_1 N σ b := by
  have hu : b'.exists_adjoin_coeffs_of_valuation_cover N = b.exists_adjoin_coeffs_of_valuation_cover N := by
    unfold AbsoluteValueExtensionPoint.exists_adjoin_coeffs_of_valuation_cover
    congr 1
    ext s
    constructor <;> rintro ⟨hs, w, hw, hl⟩ <;> refine ⟨hs, w, hw, ?_⟩
    · rwa [h w (hN hw)] at hl
    · rwa [h w (hN hw)]
  have hc : (∀ c ∈ N.1, b'.1 (σ c) = b'.1 c) ↔ ∀ c ∈ N.1, b.1 (σ c) = b.1 c := by
    constructor <;> intro H c hc
    · rw [← h _ (hσ c hc), ← h _ (hN hc)]
      exact H c hc
    · rw [h _ (hσ c hc), h _ (hN hc)]
      exact H c hc
  unfold extension_weight_1
  split_ifs with h₁ h₂ h₂
  · exact hu
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

theorem semilinear_family_transport {N N' : IterateUpperBound L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0}
    {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_loc_15228 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (h_le_7686 : LinearIndependent Ω (j ∘ e)) (hν : is_adapted_family N' ν e) (hν' : is_adapted_family N' ν' (j ∘ e))
    (γ : Ω ≃ₐ[N'.1] Ω) {b b' : AbsoluteValueExtensionPoint L t} (hm : b.TranslatedFrame γ b') (x y : Fin r → Ω)
    (hp : (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) ∈ tag_map_of_disjoint_indices N σ j ν ν' e b') :
    (∑ i, γ (x i) • e i, ∑ i, γ (y i) • (j ∘ e) i) ∈ tag_map_of_disjoint_indices N σ j ν ν' e b := by
  have h_loc_19329 : ∀ c ∈ N'.1, b'.1 c = b.1 c := fun c hc => by rw [hm c, automorphism_fixes_base_1 γ hc]
  have residue_injective_outside_exception := extension_weight_congr σ hN hσ h_loc_19329
  have h1 : ν b (∑ i, γ (x i) • e i) = ν b' (∑ i, x i • e i) := (hν γ b b' hm x).symm
  have h2 : ν' b (∑ i, γ (y i) • (j ∘ e) i) = ν' b' (∑ i, y i • (j ∘ e) i) := (hν' γ b b' hm y).symm
  simp only [tag_map_of_disjoint_indices, exists_intermediate_field_with_indep_generators, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  rw [h1, h2, ← residue_injective_outside_exception]
  rcases hp with ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩ | ⟨-, -, hle⟩
  · left
    have hxg : x = g := period_coefficients_unique he hx
    have hjs : j (∑ i, x i • e i) = ∑ i, σ (x i) • (j ∘ e) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => h_loc_15228 _ _
    have hyx : y = fun i => σ (x i) := period_coefficients_unique h_le_7686 (hy.trans hjs)
    have h_loc_6434 : ∀ i, x i ∈ N.1 := fun i => by rw [hxg]; exact hg i
    have hγx : ∀ i, γ (x i) = x i := fun i => automorphism_fixes_base_1 γ (hN (h_loc_6434 i))
    have h_loc_14829 : ∀ i, γ (y i) = y i := fun i => by
      rw [hyx]
      exact automorphism_fixes_base_1 γ (hσ _ (h_loc_6434 i))
    simp only [hγx, h_loc_14829]
    exact ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩
  · right
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hle⟩

theorem semilinear_weight_transport {N N' : IterateUpperBound L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0}
    {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_loc_15228 : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (h_le_7686 : LinearIndependent Ω (j ∘ e)) (hν : is_adapted_family N' ν e) (hν' : is_adapted_family N' ν' (j ∘ e))
    (hlo_136 : ∀ b, Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) = both Ω j e) :
    is_adapted_family N' (paired_coordinate_norm N σ j ν ν' e) (paired_vectors j e) := by
  have hsub : ∀ b, tag_map_of_disjoint_indices N σ j ν ν' e b ⊆ Submodule.span Ω (Set.range (paired_vectors j e)) :=
    fun b p hp => by
      rw [span_range_eq_both, ← hlo_136 b]
      exact Submodule.subset_span hp
  have hmem : ∀ b (a : Fin (r + r) → Ω),
      ∑ i, a i • paired_vectors j e i ∈ Submodule.span Ω (tag_map_of_disjoint_indices N σ j ν ν' e b) := fun b a => by
    rw [hlo_136 b, ← span_range_eq_both]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have homogeneous_component_mem_move : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : AbsoluteValueExtensionPoint L t), b.TranslatedFrame γ b' → ∀ a : Fin (r + r) → Ω,
      ∑ i, a i • paired_vectors j e i ∈ tag_map_of_disjoint_indices N σ j ν ν' e b' →
        ∑ i, γ (a i) • paired_vectors j e i ∈ tag_map_of_disjoint_indices N σ j ν ν' e b := by
    intro γ b b' hm a ha
    rw [sum_smul_paired_basis] at ha ⊢
    exact semilinear_family_transport hN hσ h_loc_15228 he h_le_7686 hν hν' γ hm _ _ ha
  have hle : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : AbsoluteValueExtensionPoint L t), b.TranslatedFrame γ b' → ∀ a : Fin (r + r) → Ω,
      paired_coordinate_norm N σ j ν ν' e b (∑ i, γ (a i) • paired_vectors j e i) ≤
        paired_coordinate_norm N σ j ν ν' e b' (∑ i, a i • paired_vectors j e i) :=
    fun γ b b' hm a => by
      have hb : ∀ x, b'.1 x = b.1 (γ x) := hm
      have hl := linear_independent_of_composite he h_le_7686
      have h3 := homogeneous_component_mem_move γ b b' hm
      have h4 := hmem b' a
      have h5 := hsub b'
      have key := span_containment_transfer (G := Ω ≃ₐ[N'.1] Ω) γ hb hl h5 h3 a h4
      exact key
  intro γ b b' hm a
  apply le_antisymm
  · have hm' : b'.TranslatedFrame γ.symm b := fun x => by rw [hm, AlgEquiv.apply_symm_apply]
    have h := hle γ.symm b' b hm' fun i => γ (a i)
    have hs : ∑ i, γ.symm ((fun i => γ (a i)) i) • paired_vectors j e i = ∑ i, a i • paired_vectors j e i :=
      Finset.sum_congr rfl fun i _ => by simp only [AlgEquiv.symm_apply_apply]
    exact (congrArg (paired_coordinate_norm N σ j ν ν' e b') hs.symm).trans_le h
  · exact hle γ b b' hm a

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedLinearIndependence

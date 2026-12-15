import P.CommonValuationCriteria_M26430

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.GaloisIntermediateFields

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem adapted_family_transfer {N N' : IterateUpperBound L t} (hle : N.1 ≤ N'.1) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {e : Fin r → V}
    (hR : is_adapted_family N ν e) : is_adapted_family N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem tensor_map_of_pure_tensor_formula {N N' : IterateUpperBound L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem matrix_smul_sum_comp (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem valued_family_linear_combination {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {e : Fin r → V} (hR : is_adapted_family N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : AbsoluteValueExtensionPoint L t} (hm : b.TranslatedFrame γ b') (G : Fin r → Fin r → Ω)
    (h_loc_1051 : valued_family_condition b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    valued_family_condition b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [matrix_smul_sum_comp]
  simp only [hsum]
  rw [← hR γ b b' hm, ← matrix_smul_sum_comp, h_loc_1051]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end w_arith.IntermediateFieldIndependence_2.GaloisIntermediateFields

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField

theorem galois_valuation_extension : common_valuation_height_condition := by
  intro _ h_loc_18844 _ h_arg_1597 h_arg_13245 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := h_loc_18844 L Ω t hB
  obtain ⟨-, -, -, h_loc_3500⟩ := h_arg_1597 L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ h_loc_3500
  have hD : ∀ b : AbsoluteValueExtensionPoint L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      valued_family_condition b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => h_arg_13245 L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg h_loc_1051 using hD
  obtain ⟨N', hle, hmem, h_loc_22745⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, GaloisIntermediateFields.adapted_family_transfer hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', h_loc_19963⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' h_loc_19963
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => GaloisIntermediateFields.tensor_map_of_pure_tensor_formula h_loc_22745 γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine GaloisIntermediateFields.valued_family_linear_combination hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using h_loc_1051 b'

end w_arith.IntermediateFieldIndependence_2

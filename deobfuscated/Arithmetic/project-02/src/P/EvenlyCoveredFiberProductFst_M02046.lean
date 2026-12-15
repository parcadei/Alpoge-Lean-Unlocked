import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Set Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core

private theorem evenly_covered_fiber_product_fst {Y W B I : Type} [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace B] [TopologicalSpace I] {a : Y → B} {b : W → B} (ha : Continuous a) {y : Y}
    (h : IsEvenlyCovered b (a y) I) : IsEvenlyCovered (fiber_product_fst a b) y I := by
  obtain ⟨hI, U, hyU, hU, h_subset_15, H, hH⟩ := h
  have hmem : ∀ z : fiber_product_fst a b ⁻¹' (a ⁻¹' U), z.1.1.2 ∈ b ⁻¹' U := fun z => by
    have h1 : a z.1.1.1 ∈ U := z.2
    rw [mem_preimage, ← z.1.2]
    exact h1
  have hlo_120 : ∀ w : (a ⁻¹' U) × I, a w.1.1 = b (H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, a ⁻¹' U, hyU, hU.preimage ha,
    hU.preimage (ha.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1), hlo_120 w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨a z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1),
              hlo_120 w⟩, w.1.2⟩⟩ : b ⁻¹' U) = H.symm (⟨a w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by unfold fiber_product_fst at *; fun_prop
        continuous_invFun := by unfold fiber_product_fst at *; fun_prop }
  · intro; rfl

private theorem encard_fiber_product_fiber {Y W B : Type} (a : Y → B) (b : W → B) (y : Y) :
    (fiber_product_fst a b ⁻¹' {y}).encard = (b ⁻¹' {a y}).encard := by
  have hinj : InjOn (fun z : {z : Y × W // a z.1 = b z.2} => z.1.2) (fiber_product_fst a b ⁻¹' {y}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, fiber_product_fst] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : {z : Y × W // a z.1 = b z.2} => z.1.2) '' (fiber_product_fst a b ⁻¹' {y}) = b ⁻¹' {a y} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, fiber_product_fst] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(y, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage]

theorem topological_continuity_condition : continuous_field_extension_condition := by
  intro k d Y W B _ _ _ C a b O ha h_mem_745 hb
  have hcov : IsCoveringMapOn (fiber_product_fst a b) C.Ω := fun y hy =>
    (evenly_covered_fiber_product_fst ha (hb (a y) (h_mem_745 hy))).to_isEvenlyCovered_preimage
  refine ⟨hcov, fun hd => ⟨hcov, fun y hy => ?_⟩⟩
  rw [encard_fiber_product_fiber, hd (a y) (h_mem_745 hy)]

end w_arith.PolynomialLinearAlgebra_1.Core

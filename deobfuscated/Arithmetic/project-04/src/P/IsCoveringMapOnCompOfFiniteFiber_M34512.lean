import P.OpenSectionFamily_M03102

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.GeneratedSubspaceIntegration
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem encard_preimage_of_constant_fibers {E B : Type*} {q : E → B} {F : Set B} (hF : F.Finite) {d : ℕ}
    (h : ∀ b ∈ F, (q ⁻¹' {b}).encard = d) : (q ⁻¹' F).encard = d * F.encard := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp
  | @insert b F hb _ ih =>
    rw [encard_insert_of_notMem hb, insert_eq, preimage_union,
      encard_union_eq ((disjoint_singleton_left.mpr hb).preimage q), h b (mem_insert b F),
      ih fun c hc => h c (mem_insert_of_mem b hc), mul_add, mul_one, add_comm]

theorem is_covering_map_on_comp_of_finite_fiber {A E B : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]
    {ϖ : A → E} {q : E → B} {S : Set B} (hq : IsCoveringMapOn q S) (hf : ∀ b ∈ S, (q ⁻¹' {b}).Finite)
    (hϖ : IsCoveringMapOn ϖ (q ⁻¹' S)) : IsCoveringMapOn (q ∘ ϖ) S := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, h_loc_9138⟩ := exists_open_sections_through_fiber hq hb
  have hS (x : q ⁻¹' {b}) : x.1 ∈ q ⁻¹' S := by
    rw [mem_preimage, (x.2 : q x = b)]
    exact hb
  choose W τ hxW hτ _ using fun x : q ⁻¹' {b} => exists_open_sections_through_fiber hϖ (hS x)
  have : Finite (q ⁻¹' {b}) := hf b hb
  let O' : Set B := O ∩ ⋂ x, O ∩ σ x ⁻¹' W x
  have h_loc_12522 : IsOpen O' := hσ.isOpen.inter <| isOpen_iInter_of_finite fun x =>
    (hσ.continuousOn x).isOpen_inter_preimage hσ.isOpen (hτ x).isOpen
  have h_mem_179 : b ∈ O' := ⟨hbO, mem_iInter.mpr fun x => ⟨hbO, by rw [mem_preimage, h_loc_9138]; exact hxW x⟩⟩
  have hW (x : q ⁻¹' {b}) {c : B} (hc : c ∈ O') : σ x c ∈ W x := (mem_iInter.mp hc.2 x).2
  have hσ' := hσ.mono h_loc_12522 inter_subset_left
  have hτ' (x : q ⁻¹' {b}) : OpenSectionFamily ϖ (σ x '' O') (τ x) :=
    (hτ x).mono (hσ'.isOpen_image x) (by rintro _ ⟨c, hc, rfl⟩; exact hW x hc)
  refine OpenSectionFamily.evenly_covered_of_open_sections (σ := fun (z : Σ x : q ⁻¹' {b}, ϖ ⁻¹' {x.1}) c => τ z.1 z.2 (σ z.1 c))
    ⟨h_loc_12522, ?_, fun z => ?_, fun z => ?_, fun c hc => ⟨fun z _ => ?_, ?_, fun a ha => ?_⟩⟩ h_mem_179
  · refine hσ'.continuousOn_proj.comp (fun a ha => ?_) fun a ha => ha
    have ha' : ϖ a ∈ ⋃ x, σ x '' O' := hσ'.preimage_eq_union_section_images ▸ ha
    obtain ⟨x, hx⟩ := mem_iUnion.mp ha'
    have ho : IsOpen (ϖ ⁻¹' (σ x '' O')) := by
      rw [(hτ' x).preimage_eq_union_section_images]
      exact isOpen_iUnion (hτ' x).isOpen_image
    exact ((hτ' x).continuousOn_proj.continuousAt (ho.mem_nhds hx)).continuousWithinAt
  · exact ((hτ z.1).continuousOn z.2).comp (hσ'.continuousOn z.1) fun c hc => hW z.1 hc
  · rw [← image_image (τ z.1 z.2) (σ z.1)]
    exact (hτ' z.1).isOpen_image z.2
  · change q (ϖ (τ z.1 z.2 (σ z.1 c))) = c
    rw [(hτ z.1).section_apply_eq z.2 (hW z.1 hc), hσ'.section_apply_eq z.1 hc]
  · rintro ⟨x, i⟩ - ⟨y, k⟩ - e
    have e' : τ x i (σ x c) = τ y k (σ y c) := e
    obtain rfl : x = y := (hσ'.bijOn c hc).injOn (mem_univ x) (mem_univ y) <|
      ((hτ x).section_apply_eq i (hW x hc)).symm.trans ((congrArg ϖ e').trans ((hτ y).section_apply_eq k (hW y hc)))
    rw [((hτ x).bijOn _ (hW x hc)).injOn (mem_univ i) (mem_univ k) e']
  · obtain ⟨x, -, hx⟩ := (hσ'.bijOn c hc).surjOn (show ϖ a ∈ q ⁻¹' {c} from ha)
    obtain ⟨i, -, hi⟩ := ((hτ x).bijOn _ (hW x hc)).surjOn (show a ∈ ϖ ⁻¹' {σ x c} from hx.symm)
    exact ⟨⟨x, i⟩, mem_univ _, hi⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.GeneratedSubspaceIntegration

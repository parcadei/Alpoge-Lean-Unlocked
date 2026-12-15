import P.InvariantSiegelFamily_M10740
import P.MapPowAndAevalOfMapMulRight_M03869

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem field_coordinate_relations.mono {Φ Φ' : Finset F} {s : ι → F} (h : field_coordinate_relations Φ s) (hΦ : Φ ⊆ Φ') : field_coordinate_relations Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem exists_related_labelled_polynomials {s : ι → F} (hs : s ≠ 0) : ∃ Φ, field_coordinate_relations Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem exists_common_coordinate_relations {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, field_coordinate_relations Φ s ∧ field_coordinate_relations Φ s' := by
  obtain ⟨Φ, h⟩ := exists_related_labelled_polynomials hs
  obtain ⟨Φ', h'⟩ := exists_related_labelled_polynomials hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem Num_100.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : Num_100 L t Φ' s σ) (hΦ : Φ ⊆ Φ') : Num_100 L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ}

theorem transport_mem_compact_chart {s : ι → K} (hs : s ≠ 0) : ∃ T : DerivationEmbeddingInvariance K, T.1 = Finset.univ.image s ∧ exists_multiple_of_eigenvalue_mem s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem ring_hom_comp_ne_zero {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem IsForm_1.exists_exponential_counting_parameters (h : IsForm_1 L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : field_coordinate_relations Φ s) (hs' : field_coordinate_relations Φ s') (hσ : Num_100 L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (exists_multiple_of_eigenvalue_mem (algebraMap C.F K ∘ s')) (exists_multiple_of_eigenvalue_mem (algebraMap C.F K ∘ s)) = Inter.exists_exponential_counting_parameters L t s' s σ := by
  obtain ⟨T, hT, e⟩ := transport_mem_compact_chart (ring_hom_comp_ne_zero (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := transport_mem_compact_chart (ring_hom_comp_ne_zero (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end w_arith.ValuedFieldExtensions_5.Inter

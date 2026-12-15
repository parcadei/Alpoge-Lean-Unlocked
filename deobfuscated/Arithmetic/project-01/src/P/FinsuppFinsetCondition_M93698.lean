module
public import P.FiniteFamilyCondition_M17961

public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

variable {ι B κ : Type*}

private lemma support_vertex_not_mem [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → polynomial_algebra_2 ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (vertex_coefficient_transform vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [vertex_coefficient_transform, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases wed_100 : vertex a ∈ K
  · simp [wed_100] at ha
  · exact ⟨wed_100, fun h0 => ha (by simp [wed_100, h0])⟩

private lemma selected_coordinate_nonneg (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (selected_integer_index i₀ a) := by
  simpa [selected_integer_index, h] using h.choose_spec

theorem finsupp_finset_condition : vertex_transform_support_and_weight_condition := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨wed_100, ha⟩ := support_vertex_not_mem ha
    have hcard := hc.card_eq (insert (selected_integer_index i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem wed_100] at hcard
    omega
  · obtain ⟨-, ha⟩ := support_vertex_not_mem ha
    by_cases hiv : i = selected_integer_index i₀ a
    · exact hiv ▸ selected_coordinate_nonneg i₀ (hneg _ l a ha)
    · exact hc.supported_on_of_depends_on _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (support_vertex_not_mem ha).2

end w_arith.AbelianHeights_1.curve_open_pair_data

module
public import P.FiniteFamilyCondition_M17961

public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

private theorem support_alternating_face_sum_subset {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → polynomial_algebra_2 ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (alternating_face_sum c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [alternating_face_sum, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => eva_108 (by simp [h])⟩

theorem coboundary_preserves_twist_and_raises_degree : alternating_face_sum_coefficient_laws := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J blo_104 => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold alternating_face_sum at blo_104
    obtain ⟨j, hj, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero blo_104
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => eva_108 (by simp [h])]
  · obtain ⟨j, -, ha⟩ := support_alternating_face_sum_subset ha
    exact hc.supported_on_of_depends_on _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := support_alternating_face_sum_subset ha
    exact hc _ l a ha

end w_arith.AbelianHeights_1.curve_open_pair_data

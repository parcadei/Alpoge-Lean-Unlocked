import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_restriction_property : valued_extension_criterion := by
  intro hC hK h_le_3895 hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := h_le_3895 L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.filtration_data_of_injective_cast.filter fun β => e β.1 < e (S.adj_100 β).1
  have mul_pair_indexed_matrix_apply : ∀ β, β ∈ B ↔ β ∈ S.filtration_data_of_injective_cast ∧ e β.1 < e (S.adj_100 β).1 := fun β => Finset.mem_filter
  have exi_200 : ∀ β ∈ S.filtration_data_of_injective_cast, β ∉ B ↔ S.adj_100 β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.mem_moved_set_iff_1.1 hβ))
    rw [mul_pair_indexed_matrix_apply, mul_pair_indexed_matrix_apply, S.adjoint_mem_iff, S.pointwise_refl_eq_1]
    simp only [hβ, true_and]
    omega
  have card : S.filtration_data_of_injective_cast.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.filtration_data_of_injective_cast) fun β => e β.1 < e (S.adj_100 β).1
    have h2 : (S.filtration_data_of_injective_cast.filter fun β => ¬e β.1 < e (S.adj_100 β).1) = B.image S.adj_100 := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.adj_100 β, (exi_200 β h.1).1 fun hh => h.2 ((mul_pair_indexed_matrix_apply β).1 hh).2, S.pointwise_refl_eq_1 β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (mul_pair_indexed_matrix_apply γ).1 hγ
      exact ⟨S.adjoint_mem_iff.2 h3.1, by rw [S.pointwise_refl_eq_1]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.adjoint_relation_injective_1] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.adj_100 hn.full fun β hβ =>
    ⟨hn.glue β ((mul_pair_indexed_matrix_apply β).1 hβ).1, fun h => (exi_200 β ((mul_pair_indexed_matrix_apply β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have exists_theta_mem_mul_with_smul_identity := fun q hq (h : ∀ β ∈ S.filtration_data_of_injective_cast, β.2.val (q β.1) = (S.adj_100 β).2.val (q (S.adj_100 β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((mul_pair_indexed_matrix_apply β).1 hβ).1
  refine ⟨by omega, exists_theta_mem_mul_with_smul_identity, fun β β' hβ => ⟨fun h => by_contra fun eva_108 => ?_, ?_⟩⟩
  · let χ : S.monodromy_comparison_condition → L := fun γ => if γ = β ∨ γ = S.adj_100 β then 1 else 0
    let T : Finset S.monodromy_comparison_condition := insert β (insert β' S.filtration_data_of_injective_cast)
    have h_loc_7470 : ∀ γ ∈ T, V.EquivariantDomainMap f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.EquivariantDomainMap f ⟨i, P⟩ → P.finrank_le_sum_local_contributions 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := exists_of_prescribed_valuation hC ((k.pow_dvd_of_mem_sup_span i f).1 (ch.pow_dvd_of_mem_sup_span i)).2
      obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hC.finite_field_condition_14 L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.monodromy_comparison_condition))
        (sigma_mk_injective (β := fun i => Place_1 L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (h_loc_7470 ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, order_sub_const_iff hC] at bracket_quadratic_form_le definable_formula_exists_arrays
      refine ⟨q, fun P hP => ?_, fun P hP => (bracket_quadratic_form_le P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (bracket_quadratic_form_le P hT).1
      · exact definable_formula_exists_arrays P hT (by rintro rfl; exact hQ hP)
    choose q bracket_quadratic_form_le definable_formula_exists_arrays using this
    obtain ⟨a, ha, hq⟩ := exists_theta_mem_mul_with_smul_identity q (fun γ hγ => bracket_quadratic_form_le _ _ hγ) fun γ hγ => by
      rw [definable_formula_exists_arrays _ _ (by simp [T, hγ]), definable_formula_exists_arrays _ _ (by simp [T, S.adjoint_mem_iff.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.adjoint_relation_injective_1.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.pointwise_refl_eq_1 β, fun h => by rw [← h]; exact (S.pointwise_refl_eq_1 γ).symm⟩
    have h4 := h.2.2 a ha
    unfold ResidueValuationFamily.ev at h4
    rw [hq, hq, definable_formula_exists_arrays _ _ (by simp [T]), definable_formula_exists_arrays _ _ (by simp [T])] at h4
    simp [χ, eva_108] at h4
  · rintro (rfl | rfl)
    · exact reciprocal_charts_of_equivariant_map V hβ
    · by_cases h : β ∈ S.filtration_data_of_injective_cast
      · exact hn.glue β h
      · rw [S.not_mem_iff_fixed.1 h]; exact reciprocal_charts_of_equivariant_map V hβ

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

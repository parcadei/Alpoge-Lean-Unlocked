module
public import P.HomogeneousKernelPresentationCondition_M15964

public section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex

private theorem graded_complex_lifting (hloc : local_cycle_lifting.{u})
    (hlift : projective_flatness_condition_1.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : GradedFreeComplex ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.signed_degree_admissible j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B} (hn : 1 ≤ n) (hw : FixedSupportCoefficients n w)
    (h_loc_7383 : weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (j + 1) m) w) (hw0 : C.graded_boundary j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → polynomial_algebra_2 ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, supported_on_variables J (v l)) ∧ (∀ l, is_homogeneous_degree (C.polynomial_bound_of_radial_contraction (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (polynomial_ring_hom ι B)).mulVec v = w J := by
  by_cases blo_104 : J.card = n
  · obtain ⟨v, h_le_771, wed_100⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.supported_on_of_depends_on J) (h_loc_7383 J) (congrFun hw0 J)
    obtain ⟨v', h_arg_8281, h_arg_12003, hv'⟩ := hlift ι B C (j + 1) J m v h_le_771 (wed_100 ▸ h_loc_7383 J)
    exact ⟨v', fun h => absurd blo_104 h, h_arg_8281, h_arg_12003, hv'.trans wed_100⟩
  · have h_le_8654 : w J = 0 := not_imp_comm.1 (hw.card_eq J) blo_104
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [h_le_8654]⟩ <;>
      simp [supported_on_variables, is_homogeneous_degree]

theorem projective_polynomial_criterion : projective_coordinate_hypothesis := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw h_loc_7383 hw0
  choose v height_cons_one_le_sum h_le_771 h_loc_18591 wed_100 using graded_complex_lifting hloc hlift hC hn hw h_loc_7383 hw0
  exact ⟨v, ⟨fun J blo_104 => not_imp_comm.1 (height_cons_one_le_sum J) blo_104, h_le_771⟩, h_loc_18591, funext wed_100⟩

end w_arith.AbelianHeights_1.curve_open_pair_data

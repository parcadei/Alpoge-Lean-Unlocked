import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace is_archimedean_place

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem finite_place_add_le_one {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem finite_place_neg_le_one {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end is_archimedean_place

open is_archimedean_place in
theorem place_is_archimedean : is_archimedean_place := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := finite_place_lattice M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := finite_place_constraint_set M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact finite_place_add_le_one (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact finite_place_neg_le_one (ha w l)
  · rintro a b ⟨h_loc_10277, hao⟩ ⟨h_loc_2699, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact finite_place_add_le_one (h_loc_10277 w hw l) (h_loc_2699 w hw l)
    · rw [Pi.add_apply]
      exact finite_place_add_le_one (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_loc_10277, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact finite_place_neg_le_one (h_loc_10277 w hw l)
    · rw [Pi.neg_apply]
      exact finite_place_neg_le_one (hao w hw k)

end w_arith.FixedDegree_1

import P.AugmentedCoordinateLevelWeightBounds_M29261

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

private lemma le_half_of_quarter_bounds {x t J L : ℝ} (blo_104 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem arithmetic_polynomial_condition_for_tuples : augmented_coordinate_level_weight_bounds := by
  intro F _ _ ι s J z u τ U V blo_104 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change lie_hom_of_commutator (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change lie_hom_of_commutator (U j) ≤ 1 / 4 * (2 * J)
      exact le_half_of_quarter_bounds blo_104 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change lie_hom_of_commutator (V j) ≤ 1 / 4 * (2 * J)
      exact le_half_of_quarter_bounds blo_104 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

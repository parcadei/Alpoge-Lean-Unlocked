import P.AevalPreservesCongruence_M69322
import P.BinaryMapPointCondition_M03585

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem finset_bound_of_submodule_growth : integer_exponent_data → lie_word_functional_list → bin_100 → ∀ de, submodule_growth_condition de → binary_map_point_card_bound_of_special_linear de := by
  intro m0 ad_cube_apply_eq_ad_apply condition_of_index_lists de h hde exi_138
  obtain ⟨c, hc, h⟩ := h hde exi_138
  obtain ⟨C, -, ad_cube_apply_eq_ad_apply⟩ := ad_cube_apply_eq_ad_apply de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x) ≠ 0 ∧ wed_100 f (f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x)) = (de : ℝ) ^ n * wed_100 f (derivation_embedding_entry_1 x) := by
    intro n
    induction n with
    | zero => exact ⟨WittCoordinateLift.reduction_ne_zero_of_even x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(ad_cube_apply_eq_ad_apply K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (ad_cube_apply_eq_ad_apply K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : wed_100 f (derivation_embedding_entry_1 x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [binary_map_height_eq, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (condition_of_index_lists de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end NumberFieldPolynomials_1.RationalBoxApproximation

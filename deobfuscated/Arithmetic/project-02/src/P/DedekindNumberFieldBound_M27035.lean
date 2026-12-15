import P.ProjectiveImageCriterion_M06805
import P.FinitePlaceApplyIntegerLeOne_M34101

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem dedekind_number_field_bound_6 : scheme_dedekind_condition_of_abs_value := by
  classical
  intro exists_bihomogeneous_coordinates image exists_filtered_section_of_degree_zero g r ε B hg h0 h1 form F E K _ _ _ _ _ _ _ j S hr prime_matrix_condition_of_siegel_geometry t good m hm
  obtain ⟨has_100, reduce⟩ := exists_filtered_section_of_degree_zero F K g j hg prime_matrix_condition_of_siegel_geometry t
  have hpos : 0 < small g := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small g) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  have key := image E m _ _ (form F E hr _ (S ∪ hT.toFinset) has_100 (fun w hw => by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) (good w hw.1)) m hm)
  have hsum : finite_place_set_weight ((S ∪ hT.toFinset : Finset _) : Set (FinitePlace F)) ≤
      finite_place_set_weight (S : Set (FinitePlace F)) + r * small g := by
    have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
      S.finite_toSet hT
    have hi := (exists_bihomogeneous_coordinates.1 F (S ∩ {w : FinitePlace F | w (small g) ≠ 1}) ∅).1
    have hb := weighted_order_bound.exceptional_places_bound.finite_place_weight_le_log (small g) hpos hT
    have hl : (finrank ℚ F : ℝ) * Real.log (small g) ≤ r * small g :=
      mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
        (Nat.cast_nonneg _)
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    unfold finite_place_set_weight at hi hb ⊢
    linarith
  intro n η a b h₁ h₂ h₃ h₄ h₅
  refine (key n η a b h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (0 : ℝ) ≤ r * small g := by positivity
  nlinarith

end w_arith.PolynomialLinearAlgebra_1.Field

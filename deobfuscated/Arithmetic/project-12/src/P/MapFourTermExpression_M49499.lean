import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace quadratic_decomposition_property_holds

theorem map_four_term_expression_1 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (four_term_expression u) = four_term_expression (f ∘ u) := by
  simp only [four_term_expression, theta_quartic_addition_formula, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem four_term_height_le_card {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : Full_1 S a) : four_term_height a ≤ count_1 (· ∈ S) := by
  refine w_arith.LevelSeven_1.Field.number_field_finiteness_condition_holds.prime_count_mono _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra wed_100
  rcases hF v wed_100 j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end quadratic_decomposition_property_holds

theorem quadratic_decomposition_property_holds : quadratic_decomposition_property := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : four_term_expression ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ conjugate_dual_list_criterion j) =
        algebraMap F (AlgebraicClosure F) (four_term_expression (a ∘ conjugate_dual_list_criterion j)) := by
      rw [quadratic_decomposition_property_holds.map_four_term_expression_1]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := quadratic_decomposition_property_holds.four_term_height_le_card S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end w_arith.PlaneOctic_1

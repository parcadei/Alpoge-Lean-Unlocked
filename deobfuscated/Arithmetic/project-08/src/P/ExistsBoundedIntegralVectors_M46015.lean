import P.HeightBoundOfLogEstimate_M33361
import P.CMFieldProperties_M78056

namespace w_arith.SmoothCurve_1
open Corollaries_1.Curves_1 Module NumberField Polynomial

def uniform_mordell_bound_2 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F), 2 ≤ C.prime_matrix_condition_of_siegel_geometry →
  G C.prime_matrix_condition_of_siegel_geometry < ENat.card C.FieldValuedPoint → ∃ (P : F[X][X]) (t y : C.field), IntegralProjectiveFamily P t y ∧ Corollaries_1.Curves_1.DegreeLe_1 P (G C.prime_matrix_condition_of_siegel_geometry) ∧
    height_1 P ≤ G (C.prime_matrix_condition_of_siegel_geometry + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem CMFieldProperties_1.exists_bounded_integral_vectors (w : CMFieldProperties_1) {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) : IsCurveFunctionField F C.field ∧
    C.prime_matrix_condition_of_siegel_geometry = Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry F C.field ∧ ENat.card C.FieldValuedPoint = (poi_100 F C.field).encard := by
  obtain ⟨h, filtered_piece_le_homogeneous_image, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) filtered_piece_le_homogeneous_image, ENat.card_congr e⟩

theorem mordell_bound_of_growth (w : CMFieldProperties_1) {G : ℕ → ℕ} (h : unary_growth_condition_1 G) : uniform_mordell_count_bound G := fun F _ _ C two => by
  obtain ⟨has_100, gen, card⟩ := w.exists_bounded_integral_vectors C
  rw [gen] at two ⊢
  exact card ▸ h F _ has_100 two

theorem uniform_mordell_bound_of_cm_and_growth (w : CMFieldProperties_1) {G : ℕ → ℕ} (h : intermediate_field_height_bound_spec G) : uniform_mordell_bound_2 G := fun F _ _ C two many => by
  obtain ⟨has_100, gen, card⟩ := w.exists_bounded_integral_vectors C
  rw [gen] at two many ⊢
  exact h F _ has_100 two (card ▸ many)

end w_arith.SmoothCurve_1

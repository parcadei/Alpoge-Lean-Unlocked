import Mathlib
import P.NumberFieldNormBound_M08264
import P.NormalizedFieldFunctionEqDiv_M14921
import P.RegularizedZetaEqSubOneMul_M68137
import P.EqOnPuncturedPlaneOfEqOnHalfPlane_M59122
import P.DedekindZetaCondition_M87040

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem statement_of_zeta_condition (hFE : dirichlet_series_condition) (h : com_125.dedekind_zeta_condition_1) : Statement_3 := by
  intro K _ _
  obtain ⟨W, h_loc_999, h_loc_15393, h_loc_8593⟩ := h K
  have h_diff_52 := differentiable_dedekind_function hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → zeta_function_of_equation hFE K w ≠ 0 := by
    intro w hw
    have h_loc_5482 : zeta_function_of_equation hFE K w = W w :=
      eq_on_half_plane_of_eq_on_tail (σ := 1 / 2) h_diff_52.differentiableOn h_loc_999
        (fun s hs => by rw [regularized_zeta_eq_sub_one_mul hFE K hs, h_loc_15393 s hs]) hw
    rw [h_loc_5482]
    exact h_loc_8593 w hw
  have hB : ∀ w : ℂ, 0 < w.re → (zeta_function_of_equation hFE K w = 0 ↔ DedekindSeries.column_minor_polynomial hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [normalized_field_function_eq_div hFE K hw0, div_eq_zero_iff, ← dedekind_zero_iff_minor_zero hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨zeta_function_of_equation hFE K, h_diff_52, fun s hs => regularized_zeta_eq_sub_one_mul hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : DedekindSeries.column_minor_polynomial hFE K s = 0 := (hB s hs).1 hz
    have h_loc_19918 : DedekindSeries.column_minor_polynomial hFE K (1 - s) = 0 := by
      rw [DedekindSeries.column_minor_polynomial_one_sub]
      exact hxi
    have twisted_real_part_cosine_bound : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [twisted_real_part_cosine_bound]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 h_loc_19918)
  · exact heq
  · exact absurd hz (hA s hgt)

end SchemeSetting_1

end Deduction_1

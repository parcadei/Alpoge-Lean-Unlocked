module
public import P.RationalEvalOfProjectiveValuation_M27743
public import P.CoordinateLogHeightOfIndependentRatios_M65484

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

theorem logarithmic_height_of_bombieri_lang (hF : pole_bound_height_hypothesis) (G : ℕ → ℕ) (h : bombieri_lang_height_condition_5 G) :
    coordinate_log_height_of_independent_ratios := by
  intro P m f _ exh_100 hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f exh_100
  obtain ⟨U, _, hU⟩ := exists_coordinate_subalgebra P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (point_specialization_of_base_change P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

module
public import P.FinitePlaceOrder_M44073

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma natural_inequality_mono_1 {ε K K' : ℝ} (h : NaturalInequalityAt_1 ε K) (hK : K ≤ K') : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma exists_uniform_hypersurface_bound (hInt : szpiro_pairing_condition) (habc : SmoothHypersurfaceEstimates) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ gcd_normalized_abc_bound ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (natural_inequality_mono_1 hK (le_max_left _ _))⟩

theorem dedekind_curve_of_integral_data (hInt : szpiro_pairing_condition) (h_loc_14065 : cube_square_gap_bound_of_abc)
    (h_arg_880 : szpiro_estimate) : szpiro_condition_4 := by
  intro habc
  refine h_arg_880 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_uniform_hypersurface_bound hInt habc hε
  exact ⟨K, h_loc_14065 ε K hε hε' hK h⟩

theorem curve_bound_of_integrality (hInt : szpiro_pairing_condition) (h_loc_14065 : uniform_error_of_szpiro_bound)
    (h_arg_880 : szpiro_bound_4) : szpiro_estimate_1 := by
  intro habc
  refine h_arg_880 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_uniform_hypersurface_bound hInt habc hε
  exact ⟨K, h_loc_14065 ε K hε hε' hK h⟩

theorem dedekind_estimate_of_integrality (hInt : szpiro_pairing_condition) (h_loc_3049 : uniform_error_of_szpiro_bound)
    (h_loc_8485 : finite_place_order_hypothesis) (h_loc_14065 : szpiro_bound_of_conjecture_and_uniform_error) (h_arg_880 : szpiro_hypothesis) : szpiro_growth_of_hypersurface_estimates := by
  intro habc
  refine h_arg_880 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_uniform_hypersurface_bound hInt habc hε
  exact ⟨K, h_loc_14065 ε K hε hε' hK h_loc_8485 (h_loc_3049 ε K hε hε' hK h)⟩

theorem szpiro_of_local_estimates (h_loc_8050 : szpiro_growth_of_hypersurface_estimates) (h_loc_18029 : szpiro_inequality) :
    szpiro_conjecture_7 :=
  fun habc => h_loc_18029 (h_loc_8050 habc)

theorem curve_estimate_of_smooth_hypersurfaces (h_loc_8050 : szpiro_growth_of_hypersurface_estimates) (filtered_interpolant : szpiro_bound_condition) :
    SmoothHypersurfaceEstimates → szpiro_uniformity_condition :=
  fun habc => filtered_interpolant (h_loc_8050 habc)

end Corollaries_1

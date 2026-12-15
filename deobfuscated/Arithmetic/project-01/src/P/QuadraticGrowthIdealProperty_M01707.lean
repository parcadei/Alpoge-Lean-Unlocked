module
public import P.ThetaValueComplexityBound_M28495
public import P.CardUpperTriangularIndices_M86901

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

variable {g M : ℕ}

theorem quadratic_growth_ideal_property {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : level_slope_condition level slope)
    (hM : 0 < M) (hdvd : genus_level_bound level g ∣ M) : bombieri_lang_height_condition g M (quadratic_growth_sequence slope g M) := by
  obtain ⟨hpos, h4, h_mem_816⟩ := h g
  obtain ⟨h_lt_1150, -, h_loc_22756⟩ := h (g + 1)
  have h_loc_23842 : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_loc_3622 : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have wed_100 : fourier_vanishing_criterion_1 g M (max 1 (slope g M)) := (h_mem_816 M hM h_loc_23842).mono (le_max_right _ _)
  have hv' : fourier_vanishing_criterion_1 (g + 1) M (max 1 (slope (g + 1) M)) :=
    (h_loc_22756 M hM h_loc_3622).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h_loc_21736 : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have h_loc_11125 : 4 ∣ M := h4.trans h_loc_23842
  unfold quadratic_growth_sequence
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (theta_value_complexity_bound hM wed_100 h1 a).mono (by omega)
  · have blo_104 := derivation_divergence_bound hM wed_100 h1 f
    exact blo_104.mono (by omega)
  · exact (theta_matrix_value_bound hM wed_100 h1 E).mono (by omega)
  · exact (theta_bound_of_succ_genus hM h_loc_11125 (fun a => theta_value_complexity_bound hM hv' h_loc_21736 a) f c).mono (by omega)

theorem polynomial_bound_of_level_slope {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : level_slope_condition level slope) :
    growth_comparison_1 (genus_level_bound level) (height_slope_bound slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : quadratic_growth_sequence slope g M ≤ height_slope_bound slope (g + M) := by
    unfold height_slope_bound
    calc quadratic_growth_sequence slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), quadratic_growth_sequence slope g M' :=
          Finset.single_le_sum (f := fun M' => quadratic_growth_sequence slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), quadratic_growth_sequence slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), quadratic_growth_sequence slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := quadratic_growth_ideal_property h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (curve_point_vanishing_of_fiber_hypotheses E).mono hle,
    fun f c => (integer_ring_criterion_of_saturation f c).mono hle⟩

end w_arith.AbelianHeights_1.RankOneRootRelations

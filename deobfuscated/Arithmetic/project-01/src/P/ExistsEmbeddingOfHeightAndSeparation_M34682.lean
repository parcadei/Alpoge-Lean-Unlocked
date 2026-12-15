import Mathlib
import P.BetaMemCompatiblePoints_M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P

open Filter Topology UpperHalfPlane Metric PolynomialDifferentials_1
open scoped MatrixGroups Modular

theorem exists_embedding_of_height_and_separation (hJ1 : complex_sequence_estimate) (hJ2 : mutual_dependence_and_separation_1) (h_le_3288 : height_condition_finitely_generated_subfield) : exists_embedding_of_dvd_discr := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, block_fractional_action, h_arg_10287, h_arg_2446, h_arg_8052, -⟩ := h_le_3288.2 n V i hi
  choose h_arg_14754 h_loc_3213 ProductCoordinateModel h_arg_12475 h_arg_12180 h_arg_14813 h_arg_8310 using h_le_3288.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ matrix_point_compatibility then ball z0 (h_arg_14754 z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have h_subset_84 : K ⊆ matrix_point_compatibility := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, backward_orbit_weight_2, hcov⟩ := hK.elim_nhds_subcover U (fun z0 h_loc_8439 => by
    have h := h_subset_84 h_loc_8439
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (h_loc_3213 z0 h))
  let TorsionUniformization_1 : ℂ → Set (FinitePadicDifferentialData n) := fun z0 => if h : z0 ∈ matrix_point_compatibility then ProductCoordinateModel z0 h else ∅
  refine ⟨block_fractional_action ∪ ⋃ z0 ∈ t, TorsionUniformization_1 z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = complex_differential_factor z0}, ?_, ?_⟩
  · refine h_arg_10287.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [TorsionUniformization_1]
    split_ifs with h
    exacts [h_arg_12475 z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (h_arg_2446 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [TorsionUniformization_1] at hβ
      split_ifs at hβ with h
      · exact h_arg_12180 z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (complex_differential_factor z0)
  · intro x hx
    obtain ⟨h_lt_532, h_le_4907⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd h_lt_532
    have hτ : modular_function (g • h_lt_532) = x i := by rw [(hJ1.2.1 g h_lt_532).1, h_le_4907]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • h_lt_532 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have h_mem_2001 : ∀ k, z k ∈ matrix_point_compatibility := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • h_lt_532).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have h_loc_6635 : complex_coordinate_transform_1 z = x := by
      funext k
      simp only [complex_coordinate_transform_1, z]
      split_ifs with hk
      · subst hk
        rw [complex_restrict_upper_half_plane, hτ]
      · rw [complex_restrict_upper_half_plane, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • h_lt_532 : ℍ) : ℂ) := by simp [z]
    have hxV : complex_coordinate_transform_1 z ∈ V.V := h_loc_6635 ▸ hx
    have key : ∀ β : FinitePadicDifferentialData n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = arithmeticAction_1 γ (β.β u) →
        x ∈ complex_coordinate_transform_1 '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← h_loc_6635, h, complex_transform_action_invariant hJ1 γ (fun k => beta_mem_compatible_points β (subset_matrix_point_compatibility hu) k)]
    by_cases hY : Y < (g • h_lt_532).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_arg_8052 z h_mem_2001 hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have h_loc_21611 : ((g • h_lt_532 : ℍ) : ℂ) ∈ K := ⟨g • h_lt_532, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov h_loc_21611
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, h_arg_2810, h_loc_8439⟩ := h0
      have h_loc_19528 := h_subset_84 (backward_orbit_weight_2 z0 h_arg_2810)
      simp only [U, dif_pos h_loc_19528] at h_loc_8439
      by_cases heq : ((g • h_lt_532 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion h_arg_2810 ⟨hx, by rw [← heq, complex_restrict_upper_half_plane, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < h_arg_14754 z0 h_loc_19528 := by
          rw [hzi, ← dist_eq_norm]
          exact h_loc_8439
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_arg_14813 z0 h_loc_19528 z h_mem_2001 hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion h_arg_2810 (by simp only [TorsionUniformization_1, dif_pos h_loc_19528]; exact hβ)

end EllipticFunctionArithmetic.P

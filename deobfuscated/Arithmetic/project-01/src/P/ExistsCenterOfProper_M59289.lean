import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.ToRealMul_M14486
import P.PadicLieComparison_M34245
import P.PolynomialContinuityConditionHolds_M11101
import P.DyadicBoundMono_M64650
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def rational_matrix_locus_1 (t : upper_half_plane_relation g ℚ) : Set (WittCoordinateLift g) :=
  {τ | τ ∈ exi_130 g ∧ ∀ A : upper_half_plane_relation g ℚ, PlaceSpecialization A → A * t = t * A → complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ}

private lemma exists_center_of_proper_1 (t : upper_half_plane_relation g ℚ) (ht : PlaceSpecialization t) : ∃ 𝔠 : Lie g, ∀ τ ∈ rational_matrix_locus_1 t,
    lie_subspace_compatible 𝔠 τ ∧ complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔠 ∧ derivation_residue_set 𝔠 ⊓ dist_le_of_approximates_linear τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, h_arg_11876, h_arg_14337⟩, -, hz, -⟩ := exponential_coordinate_list_holds g
  obtain ⟨h_arg_8782, h_arg_10155, h_arg_9104⟩ := hz {t}
  obtain ⟨h_arg_2304, -, h_arg_6339⟩ := hz {B | PlaceSpecialization B ∧ B * t = t * B}
  refine ⟨sInf {h_arg_8782, h_arg_2304, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({h_arg_8782, h_arg_2304, 𝔰} : Set (Lie g)) → PlaceSpecialization A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(h_arg_11876 A).1 hA.2.2, (h_arg_10155 A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ derivation_residue_set (sInf ({h_arg_8782, h_arg_2304, 𝔰} : Set (Lie g))), complex_of_rooted_direction_system τ * Y = Y * complex_of_rooted_direction_system τ := by
    intro Y hY
    have hle : derivation_residue_set (sInf ({h_arg_8782, h_arg_2304, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (complex_of_rooted_direction_system τ) - LinearMap.mulRight ℝ (complex_of_rooted_direction_system τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, h_loc_14065⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs h_loc_14065
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have blo_104 := ((coefficient_norm_estimate g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro h_mem_1809
    rcases h_mem_1809 with h | h | h
    · rw [h, h_arg_9104]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, h_arg_6339]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, h_arg_14337]
      exact blo_104.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨h_exists_169, h_loc_20638⟩ := Submodule.mem_inf.mp hY
    have hsum : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := by
      simpa only [dist_le_of_approximates_linear, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using h_loc_20638
    rw [← hcomm Y h_exists_169, ← two_smul ℝ] at hsum
    have h0 : complex_of_rooted_direction_system τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ) * Y := by rw [blo_104.1, neg_neg, Matrix.one_mul]
      _ = -(complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem analytic_matrix_locus_countable_and_sd_zero : continuous_polynomial_condition_17 := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : WittCoordinateLift g | complex_matrix_function_condition τ} ⊆ ⋃ t : upper_half_plane_relation g ℚ, {τ | PlaceSpecialization t ∧ τ ∈ rational_matrix_locus_1 t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (upper_half_plane_relation g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, h_arg_218⟩ := exists_center_of_proper_1 t ht
    obtain ⟨h_loc_12790, hcx, hbot⟩ := h_arg_218 τ hτ
    obtain ⟨h_mem_759, h_le_1086, -⟩ := (polynomial_continuity_holds g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := polynomial_continuity_condition_holds_3 g 𝔠 τ h_loc_12790
    have h_subset_50 : analytic_sequence_of_auxiliary_hypotheses 𝔠 τ ⊆ analytic_sequence_of_auxiliary_hypotheses ⊥ τ := (h4 ⊥ h_mem_759).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (h_arg_218 τ' hτ').2.1 hcx⟩
    have := h_subset_50 hmem
    rw [h_le_1086, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, h_arg_218⟩ := exists_center_of_proper_1 t ht
    obtain ⟨-, hcx, hbot⟩ := h_arg_218 τ ⟨hs, hτ⟩
    have hmt : subobject_of_weighted_submodule τ ≤ 𝔠 := ((exponential_coordinate_list_holds g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : derivation_residue_set (subobject_of_weighted_submodule τ) ≤ derivation_residue_set 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : derivation_residue_set (subobject_of_weighted_submodule τ) ⊓ dist_le_of_approximates_linear τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd dyadic_quadratic_valuation_bound
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end SiegelGeometry

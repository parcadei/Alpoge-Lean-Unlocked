import Mathlib
import P.PolynomialAtlasHypotheses_M88753

set_option autoImplicit false

namespace is_admissible_matrix.K

open Topology Filter

theorem siegel_height_consequence : is_admissible_matrix.cocharacter_continuity_condition_1 := by
  intro κ _ D 𝓕 h_loc_19411 h_loc_1476 h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have h_loc_22970 : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage h_loc_19411 isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have h_loc_999 : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo h_ne_zero_681
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, polynomial_span_condition_holds⟩ := hV
        exact ⟨v, hv1, Or.inr polynomial_span_condition_holds⟩
      · obtain ⟨v, wed_100⟩ := h_ne_zero_681
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, wed_100, hc⟩
        obtain ⟨z, hzV, h_loc_5154⟩ := (mem_closure_iff.mp hvc) V hVo wed_100
        by_contra hno
        have h_le_5983 : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have house_zero_2 : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter h_loc_19411).mem_nhds ⟨hzV, h_loc_5154⟩] with w hw
          by_contra hfw
          exact h_le_5983 w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_loc_1476.isPreconnected h_loc_5154 house_zero_2 hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact h_loc_22970 f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact h_loc_999 f hf)
  obtain ⟨w, h_mem_1693, h_loc_23872⟩ := hden.inter_open_nonempty D h_loc_19411 h_loc_1476.nonempty
  refine ⟨w, h_mem_1693, fun f hf hfw w' hw' => ?_⟩
  have h_loc_7434 : w ∈ W f := Set.mem_sInter.mp h_loc_23872 _ ⟨f, hf, rfl⟩
  by_contra eva_108
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => eva_108 (h w' hw')
  simp only [W, if_neg h] at h_loc_7434
  rcases h_loc_7434 with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure h_mem_1693)

end is_admissible_matrix.K

module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.RealFinset
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem exists_reindexed_component_bound [Nonempty α] (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.analytic_component_size (fun ω => X ω ≠ m (W ω)) ≤ (μ.nonempty_limit_model_reindex W).analytic_component_size (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨auxiliary_coefficient_polynomial, h_loc_19122⟩ : ∃ auxiliary_coefficient_polynomial : γ → ℝ, ∀ b, auxiliary_coefficient_polynomial b = μ.analytic_component_size fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_5184, h_arg_12336⟩ : ∃ h_arg_5184 : α → γ → ℝ, ∀ a b, h_arg_5184 a b = μ.analytic_component_size fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → h_arg_5184 (X ω) b ≤ h_arg_5184 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => h_arg_5184 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have h_le_106 : ∀ a b, h_arg_5184 a b ≤ auxiliary_coefficient_polynomial b := fun a b => by
    rw [h_arg_12336, h_loc_19122]; unfold AdicLiftingConditions.analytic_component_size
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have h_le_7046 : ∀ a b, 0 ≤ h_arg_5184 a b := fun a b => by
    rw [h_arg_12336]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = auxiliary_coefficient_polynomial b - h_arg_5184 a b := by
    intro a b
    rw [h_loc_19122, h_arg_12336, AdicLiftingConditions.analytic_component_size, AdicLiftingConditions.analytic_component_size, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have h_mem_832 : (μ.nonempty_limit_model_reindex W).analytic_component_size (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / auxiliary_coefficient_polynomial (W ω) * (auxiliary_coefficient_polynomial (W ω) - h_arg_5184 (X ω) (W ω)) := by
    unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.nonempty_limit_model_reindex
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [h_loc_19122]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [h_mem_832]
  calc μ.analytic_component_size (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (auxiliary_coefficient_polynomial b - h_arg_5184 (m b) b) := by
        rw [AdicLiftingConditions.analytic_component_size, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / auxiliary_coefficient_polynomial b * (auxiliary_coefficient_polynomial b - h_arg_5184 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have qua_113 : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = auxiliary_coefficient_polynomial b := by rw [h_loc_19122, AdicLiftingConditions.analytic_component_size]
        rw [qua_113]
        rcases (h_le_7046 (m b) b).trans (h_le_106 (m b) b) |>.eq_or_lt with h0 | h0
        · have := h_le_106 (m b) b
          rw [← h0] at this ⊢
          have h' : h_arg_5184 (m b) b = 0 := le_antisymm this (h_le_7046 _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / auxiliary_coefficient_polynomial (W ω) * (auxiliary_coefficient_polynomial (W ω) - h_arg_5184 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((h_le_7046 (X ω) (W ω)).trans (h_le_106 _ _)))
        linarith [hm (W ω) ω hω rfl]

end Corollaries_1.SumProduct_1.RealFinset

module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteRealSums
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ h_arg_3901 α β : Type}

theorem entropy_eq_sum_neg_mul_log (μ : AdicLiftingConditions Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.exists_uniform_residue_bound X = ∑ x ∈ s, negMulLog (μ.analytic_component_size fun ω => X ω = x) := by
  unfold AdicLiftingConditions.exists_uniform_residue_bound
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [AdicLiftingConditions.analytic_component_size, hempty]

theorem residue_bound_eq_of_equal_laws (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.analytic_component_size fun ω => E (X ω)) = ν.analytic_component_size fun ω => E (Y ω)) : μ.exists_uniform_residue_bound X = ν.exists_uniform_residue_bound Y := by
  rw [entropy_eq_sum_neg_mul_log μ X (subset_union_left (s₂ := ν.supp.image Y)),
    entropy_eq_sum_neg_mul_log ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem joint_information_eq_of_same_law (μ : AdicLiftingConditions Ω) (ν : AdicLiftingConditions Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.analytic_component_size fun ω => E (X ω, Y ω)) = ν.analytic_component_size fun ω => E (X' ω, Y' ω)) :
    μ.joint_information X Y = ν.joint_information X' Y' := by
  unfold AdicLiftingConditions.joint_information
  rw [residue_bound_eq_of_equal_laws μ ν _ _ fun E => h E, residue_bound_eq_of_equal_laws μ ν Y Y' fun E => h fun p => E p.2]

theorem component_size_eq_filter_ratio (s : Finset Ω) (E : Ω → Prop) :
    (AdicLiftingConditions.exists_uniform_eventual_bound s).analytic_component_size E = #(s.filter E) / #s := by
  simp [AdicLiftingConditions.analytic_component_size, AdicLiftingConditions.exists_uniform_eventual_bound, div_eq_mul_inv]

theorem uniform_product_event_density (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((AdicLiftingConditions.exists_uniform_eventual_bound A).witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound B)).analytic_component_size E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [AdicLiftingConditions.analytic_component_size, AdicLiftingConditions.witt_filtration_finset_prod, AdicLiftingConditions.exists_uniform_eventual_bound, div_eq_mul_inv, mul_comm]

theorem uniform_product_mass (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_arg_3901) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (AdicLiftingConditions.exists_uniform_eventual_bound (A ×ˢ B ×ˢ C)).analytic_component_size (fun ω => E (ω.1, ω.2.1)) = ((AdicLiftingConditions.exists_uniform_eventual_bound A).witt_filtration_finset_prod (AdicLiftingConditions.exists_uniform_eventual_bound B)).analytic_component_size E := by
  rw [component_size_eq_filter_ratio, uniform_product_event_density]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have analytic_geometry : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ analytic_geometry]

theorem component_size_reindex {γ : Type} (μ : AdicLiftingConditions Ω) (W : Ω → γ) (hμ : μ.adic_lifting_property) (E : Ω → Prop) :
    ((μ.nonempty_limit_model_reindex W).analytic_component_size fun x => E x.1) = μ.analytic_component_size E := by
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.nonempty_limit_model_reindex
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.analytic_component_size fun ω => W ω = W ω₁ with h_loc_5588
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [h_loc_5588, AdicLiftingConditions.analytic_component_size, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.analytic_component_size (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [h_loc_5588]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem mass_product_snd {γ : Type} (μ : AdicLiftingConditions Ω) (W : Ω → γ) (hμ : μ.adic_lifting_property) (E : Ω → Prop) :
    ((μ.nonempty_limit_model_reindex W).analytic_component_size fun x => E x.2) = μ.analytic_component_size E := by
  rw [← component_size_reindex μ W hμ E]
  unfold AdicLiftingConditions.analytic_component_size AdicLiftingConditions.nonempty_limit_model_reindex
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring

end Corollaries_1.SumProduct_1.FiniteRealSums

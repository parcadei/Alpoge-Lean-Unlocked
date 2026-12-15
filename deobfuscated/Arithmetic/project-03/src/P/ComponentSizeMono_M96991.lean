module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.WeightedFiberSum
open Finset Real
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

theorem sum_fibers_mul_eq_weighted_sum (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a ∈ s.image X, g a * ∑ ω ∈ s with X ω = a, w ω = ∑ ω ∈ s, w ω * g (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]

theorem entropy_eq_sum_neg_log_fiber_mass (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.analytic_component_size fun ω' => X ω' = X ω) := by
  rw [AdicLiftingConditions.exists_uniform_residue_bound, ← sum_fibers_mul_eq_weighted_sum μ.supp μ.w X (fun a => -Real.log (μ.analytic_component_size fun ω' => X ω' = a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, AdicLiftingConditions.analytic_component_size]
  ring

theorem information_log_ratio (μ : AdicLiftingConditions Ω) (X : Ω → α) (Y : Ω → β) :
    μ.joint_information X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (μ.analytic_component_size fun ω' => Y ω' = Y ω) - Real.log (μ.analytic_component_size fun ω' => X ω' = X ω ∧ Y ω' = Y ω)) := by
  rw [AdicLiftingConditions.joint_information, entropy_eq_sum_neg_log_fiber_mass, entropy_eq_sum_neg_log_fiber_mass, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  ring

theorem weighted_information_bound (μ : AdicLiftingConditions Ω) (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.adic_lifting_property)
    (hQ : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → ∀ a, Q a ω = Q a ω')
    (house_nonneg_1 : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hsum : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter fun ω' => Y ω' = Y ω).image X, Q a ω ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.joint_information X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hw := hμ.1
  set self_adjoint_lie_projection_reindex : Ω → ℝ := fun ω => μ.analytic_component_size fun ω' => Y ω' = Y ω with measure_bound_1
  set h_loc_12772 : Ω → ℝ := fun ω => μ.analytic_component_size fun ω' => X ω' = X ω ∧ Y ω' = Y ω with h_arg_5651
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ω ∈ μ.supp, μ.w ω * (Real.log (self_adjoint_lie_projection_reindex ω) - Real.log (h_loc_12772 ω)) ≤
      μ.w ω * -Real.log (Q (X ω) ω) + (μ.w ω * (Q (X ω) ω * self_adjoint_lie_projection_reindex ω / h_loc_12772 ω) - μ.w ω) := by
    intro ω hω
    rcases (hw ω).eq_or_lt with h0 | hwp
    · rw [← h0]; simp
    have h1 : 0 < h_loc_12772 ω := lt_of_lt_of_le hwp
      (Finset.single_le_sum (f := μ.w) (fun i _ => hw i) (by simp [hω]))
    have h2 : h_loc_12772 ω ≤ self_adjoint_lie_projection_reindex ω := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω' h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) (fun i _ _ => hw i)
    have h3 := hpos ω hω hwp
    have ht : 0 < Q (X ω) ω * self_adjoint_lie_projection_reindex ω / h_loc_12772 ω := div_pos (mul_pos h3 (h1.trans_le h2)) h1
    have hl := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (mul_pos h3 (h1.trans_le h2)).ne' h1.ne', Real.log_mul h3.ne' (h1.trans_le h2).ne'] at hl
    nlinarith
  have hlo_133 : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * self_adjoint_lie_projection_reindex ω / h_loc_12772 ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp with Y ω = b, μ.w ω := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨h_loc_16306, h_ne_zero_1075, rfl⟩ := Finset.mem_image.mp hb
          set s := μ.supp.filter fun ω => Y ω = Y h_loc_16306 with hs
          set c : α → ℝ := fun a => ∑ ω ∈ s with X ω = a, μ.w ω with hc
          have h_loc_5629 : ∀ ω ∈ s, μ.w ω * (Q (X ω) ω * self_adjoint_lie_projection_reindex ω / h_loc_12772 ω) =
              (∑ ω ∈ s, μ.w ω) * (μ.w ω * (Q (X ω) h_loc_16306 / c (X ω))) := by
            intro ω h_arg_6023
            obtain ⟨hω, hY⟩ := Finset.mem_filter.mp h_arg_6023
            have e1 : self_adjoint_lie_projection_reindex ω = ∑ ω ∈ s, μ.w ω := by
              simp only [measure_bound_1, AdicLiftingConditions.analytic_component_size, hs, hY]
            have e2 : h_loc_12772 ω = c (X ω) := by
              simp only [h_arg_5651, AdicLiftingConditions.analytic_component_size, hc, hs, Finset.filter_filter, hY]
              congr 1
              ext ω'
              simp only [Finset.mem_filter]
              tauto
            rw [e1, e2, hQ ω hω h_loc_16306 h_ne_zero_1075 hY]
            ring
          rw [Finset.sum_congr rfl h_loc_5629, ← Finset.mul_sum]
          have hP : 0 ≤ ∑ ω ∈ s, μ.w ω := Finset.sum_nonneg fun i _ => hw i
          refine mul_le_of_le_one_right hP ?_
          rw [← sum_fibers_mul_eq_weighted_sum s μ.w X (fun a => Q a h_loc_16306 / c a)]
          refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hsum h_loc_16306 h_ne_zero_1075)
          rcases eq_or_ne (c a) 0 with h | h
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, h, mul_zero]
            exact house_nonneg_1 h_loc_16306 h_ne_zero_1075 a
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, div_mul_cancel₀ _ h]
      _ = 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
          exact hμ.2
  rw [information_log_ratio]
  calc _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (μ.w ω * (Q (X ω) ω * self_adjoint_lie_projection_reindex ω / h_loc_12772 ω) - μ.w ω)) := Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) +
        (∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * self_adjoint_lie_projection_reindex ω / h_loc_12772 ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith

theorem adic_lifting_product {μ₁ : AdicLiftingConditions Ω₁} {μ₂ : AdicLiftingConditions Ω₂} (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property) : (μ₁.witt_filtration_finset_prod μ₂).adic_lifting_property := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  show ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w p.1 * μ₂.w p.2 = 1
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

theorem sum_measure_le_of_bounded_overlap (μ : AdicLiftingConditions Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (T : Finset α) (E : Ω → Prop) :
    ∑ a ∈ T, μ.analytic_component_size (fun ω => X ω = a ∧ E ω) ≤ μ.analytic_component_size E := by
  set s := μ.supp.filter fun ω => E ω ∧ X ω ∈ T
  have e : ∀ a ∈ T, μ.analytic_component_size (fun ω => X ω = a ∧ E ω) = ∑ ω ∈ s with X ω = a, μ.w ω := by
    intro a ha
    unfold AdicLiftingConditions.analytic_component_size
    congr 1
    ext ω
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hE⟩; exact ⟨⟨h, hE, ha⟩, rfl⟩
    · rintro ⟨⟨h, hE, _⟩, rfl⟩; exact ⟨h, rfl, hE⟩
  rw [Finset.sum_congr rfl e]
  calc _ = ∑ ω ∈ s, μ.w ω := by
        convert Finset.sum_fiberwise_of_maps_to (g := X) (s := s) (t := T)
          (fun ω hω => by simp only [s, Finset.mem_filter] at hω; exact hω.2.2) μ.w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω h => by simp only [s, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩) (fun i _ _ => hμ i)

theorem event_mass_pos (μ : AdicLiftingConditions Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hw : 0 < μ.w ω) (hE : E ω) : 0 < μ.analytic_component_size E :=
  lt_of_lt_of_le hw (Finset.single_le_sum (f := μ.w) (fun i _ => hμ i)
    (by simp only [Finset.mem_filter]; exact ⟨hω, hE⟩))

theorem component_size_mono_2 (μ : AdicLiftingConditions Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun i _ _ => hμ i)

end Corollaries_1.SumProduct_1.WeightedFiberSum

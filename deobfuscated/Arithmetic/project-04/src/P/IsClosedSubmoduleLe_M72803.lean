module

public import P.FrameDistSqEqIntegral_M53332

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100.IntegralBounds_1
variable {L : Type*} [CompleteValuedLattice L]
open Con_101

theorem exists_step_product_lt (x : Mri_100 L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, is_term_conditional_prod (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have analytic_matrix_criterion_1 := CompleteValuedLattice.is_glb_val_iinf dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at analytic_matrix_criterion_1
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := analytic_matrix_criterion_1.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := val_mono (x.anti h₁.le)
  rw [relative_value_eq_sub_of_le (x.anti h₂.le)]
  linarith

theorem is_closed_step_membership {S : Set L} (hS : is_algebraic_of_mem_adjoin_1 S ⊆ S) : IsClosed {x : Mri_100 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := exists_subsequence_step_tendsto_zero lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [controlled_product_with_indicator_comm]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, mab_100⟩ := exists_step_product_lt y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, mab_100⟩

theorem is_closed_submodule_le : IsClosed {p : Mri_100 L × Mri_100 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, h_arg_14651⟩ := exists_subsequence_step_tendsto_zero lim.fst_nhds
  obtain ⟨m, hm, h_arg_7670⟩ := exists_subsequence_step_tendsto_zero (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [h_arg_14651, h_arg_7670] with a h₁ h₂
    exact le_of_eventually_le_of_limits (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact le_of_dense_bound (Measure.dense_of_ae le) fun _ h => h

end Mri_100.IntegralBounds_1
end Ari_102

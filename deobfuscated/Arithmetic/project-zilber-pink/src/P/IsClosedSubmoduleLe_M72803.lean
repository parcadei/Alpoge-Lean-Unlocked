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
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := CompleteValuedLattice.tendsto_val_iinf (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, h_loc_15673, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, h_loc_15673, ?_⟩
  rw [relative_value_eq_sub_of_le (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem is_closed_step_membership {S : Set L} (hS : is_algebraic_of_mem_adjoin_1 S ⊆ S) :
    IsClosed {x : Mri_100 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := exists_subsequence_step_tendsto_zero hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [controlled_product_with_indicator_comm]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := exists_step_product_lt p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem is_closed_submodule_le : IsClosed {p : Mri_100 L × Mri_100 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := exists_subsequence_step_tendsto_zero ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    exists_subsequence_step_tendsto_zero (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact le_of_eventually_le_of_limits (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end Mri_100.IntegralBounds_1
end Ari_102

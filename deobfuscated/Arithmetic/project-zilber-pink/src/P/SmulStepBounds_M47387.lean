module

public import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

structure IsBoundedSublattice {L : Type*} [CompleteValuedLattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, Con_101.is_term_conditional_prod a b < ε) → a ∈ 𝒟

namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

theorem measure_upper_lower_rectangle (x y : Mri_100 L) (a b : ℝ) :
    (theta_add_two_smul x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have hs : Ici a ×ˢ Iio b = Ici a ×ˢ (univ : Set ℝ) \ Ici a ×ˢ Ici b := by
    ext p
    simp only [mem_prod, mem_Ici, mem_Iio, mem_univ, Set.mem_sdiff, and_true, not_and, not_le]
    tauto
  rw [hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), real_ici_prod_univ, measure_upper_rectangle_eq_inf, rel]

theorem rel_map_le_of_subgroup_bound (x y : Mri_100 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (theta_add_two_smul x y) :=
    ((fst_mem_lp_two x y).sub (mem_lp_snd x y)).integrable_sq
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun p : ℝ × ℝ => sq_nonneg (p.1 - p.2)) hint (r ^ 2)
  rw [frame_dist_sq_eq_integral, ← measure_upper_lower_rectangle]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)) key
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  simp only [mem_Ici, mem_Iio] at hp hq
  show r ^ 2 ≤ (p - q) ^ 2
  have h1 : r ≤ p - q := by linarith
  nlinarith

theorem exists_left_step_valuation_lt (x : Mri_100 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have hanti : Antitone fun b : Iio a => x.step b := fun b c hbc => x.anti hbc
  have heq : (⨅ b : Iio a, x.step b) = x.step a := by rw [x.left a, iInf_subtype']
  have ht := CompleteValuedLattice.tendsto_val_iinf hanti
  rw [heq] at ht
  obtain ⟨b, hb⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩
end Mri_100

namespace IsBoundedSublattice
open MetricCone Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} (h : IsBoundedSublattice 𝒟)
include h

theorem indexed_sup_mem_of_forall_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_sup_approx_val a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem finite_iinf_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := by
  refine h.lim _ fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_inf_val_lt a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [relative_value_eq_sub_of_le (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem zero_step (t : ℝ) : (0 : Mri_100 L).step t ∈ 𝒟 := by
  rw [Mri_100.zero_step]
  split_ifs
  exacts [h.top, h.bot]

theorem smul_step_bounds (c : ℝ≥0) {x : Mri_100 L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.nnreal_zero_smul]
    exact h.zero_step t
  · rw [Mri_100.smul_step_bounds hc]
    exact hx _

theorem sum_step_eq_finset_sup {x y : Mri_100 L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [Mri_100.sum_step_eq_finset_sup, iInf_subtype']
  exact h.finite_iinf_mem fun _ => h.indexed_sup_mem_of_forall_mem fun b => h.inf _ (hx b) _ (hy _)

theorem is_closed_of_scheme_subset : IsClosed {y : Mri_100 L | ∀ t, y.step t ∈ 𝒟} :=
  Mri_100.is_closed_step_membership fun a ha => h.lim a ha
end IsBoundedSublattice

end Ari_102

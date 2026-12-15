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
  have h := measureReal_union (μ := theta_add_two_smul x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, real_ici_prod_univ, measure_upper_rectangle_eq_inf] at h
  rw [rel, h, add_sub_cancel_right]

theorem rel_map_le_of_subgroup_bound (x y : Mri_100 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (theta_add_two_smul x y) :=
    ((fst_mem_lp_two x y).sub (mem_lp_snd x y)).integrable_sq
  rw [← measure_upper_lower_rectangle, frame_dist_sq_eq_integral]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r ^ 2))
  have h₁ : a ≤ p.1 := hp.1
  have h₂ : p.2 < a - r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem exists_left_step_valuation_lt (x : Mri_100 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have analytic_matrix_criterion_1 := CompleteValuedLattice.is_glb_val_iinf dir
  rw [iInf_subtype'', ← x.left a] at analytic_matrix_criterion_1
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := analytic_matrix_criterion_1.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end Mri_100

namespace IsBoundedSublattice
open MetricCone Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L] {𝒟 : Set L} (h : IsBoundedSublattice 𝒟)
include h

theorem indexed_sup_mem_of_forall_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_sup_approx_val a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [controlled_product_with_indicator_comm, relative_value_eq_sub_of_le (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem finite_iinf_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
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
  · rw [MetricCone.nnreal_zero_smul]; exact h.zero_step t
  · rw [Mri_100.smul_step_bounds hc]; exact hx _

theorem sum_step_eq_finset_sup {x y : Mri_100 L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [Mri_100.sum_step_eq_finset_sup, ← iInf_subtype'']
  exact h.finite_iinf_mem fun c => h.indexed_sup_mem_of_forall_mem fun a => h.inf _ (hx _) _ (hy _)

theorem is_closed_of_scheme_subset : IsClosed {y : Mri_100 L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, wed_100⟩ := exists_left_step_valuation_lt y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = t - r - r := ⟨(t - b) / 2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε / 4)) (by positivity)
  have hsq : dist y z ^ 2 < r ^ 2 * (ε / 4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁ : rel (y.step t) (z.step (t - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((rel_map_le_of_subgroup_bound y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂ : rel (z.step (t - r)) (y.step (t - r - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((rel_map_le_of_subgroup_bound z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃ : rel (y.step (t - r - r)) (y.step t) < ε / 2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t - r), hz _, ?_⟩
  rw [derivation_correction_formula]
  linarith [rel_triangle_1 (z.step (t - r)) (y.step (t - r - r)) (y.step t)]
end IsBoundedSublattice

end Ari_102

module

public import P.LogQuadraticBound_M62385
import P.SingularChartDiscriminantCriterion_M61121

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102.ContinuousIntegration_2
open ProjectiveKobayashiChain ShiftedValuedLattice Con_101
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

theorem controlled_product_shift_invariant (s : ℝ) (a b : L) : is_term_conditional_prod (ShiftedValuedLattice.shift s a) (ShiftedValuedLattice.shift s b) = is_term_conditional_prod a b := by
  rw [derivation_correction_formula, derivation_correction_formula, relation_shift, relation_shift]

theorem residue_weight_estimate (a a' b b' : L) : |rel a b - rel a' b'| ≤ is_term_conditional_prod a a' + is_term_conditional_prod b b' := by
  have h₁ := rel_triangle_1 a a' b
  have h₂ := rel_triangle_1 a' b' b
  have h₃ := rel_triangle_1 a' a b'
  have h₄ := rel_triangle_1 a b b'
  rw [derivation_correction_formula, derivation_correction_formula, abs_le]
  constructor <;> linarith [rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

private theorem integrable_on_shifted_relation_sum {A : ℕ → ProjectiveKobayashiChain L} {a : L} (lim : Tendsto (fun n => is_term_conditional_prod (A n).pt a) atTop (𝓝 0))
    (H : ProjectiveKobayashiChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ShiftedValuedLattice.shift r a) + rel a (ShiftedValuedLattice.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ShiftedValuedLattice.shift r a) + rel a (ShiftedValuedLattice.shift r H.pt)) ≤ c / 2 := by
  refine integrable_limit_of_eventual_bound (f := fun n r => exists_monic_annihilator_of_commute H (A n) r + exists_monic_annihilator_of_commute (A n) H r)
    (fun n => (integrable_on_positive_ray ..).add (integrable_on_positive_ray ..))
    (fun n r => add_nonneg (filtration_comparison_nonneg ..) (filtration_comparison_nonneg ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [frame_dist_sq_eq_integral] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, exists_monic_annihilator_of_commute, controlled_product_self, zero_add, controlled_product_shift_invariant] using
      residue_weight_estimate H.pt H.pt (ShiftedValuedLattice.shift r (A n).pt) (ShiftedValuedLattice.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, exists_monic_annihilator_of_commute, controlled_product_self, add_zero] using
      residue_weight_estimate (A n).pt a (ShiftedValuedLattice.shift r H.pt) (ShiftedValuedLattice.shift r H.pt)

theorem dist_sq_le_of_eventually_le {A : ℕ → ProjectiveKobayashiChain L} {B : ProjectiveKobayashiChain L} (lim : Tendsto (fun n => is_term_conditional_prod (A n).pt B.pt) atTop (𝓝 0))
    (H : ProjectiveKobayashiChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrable_on_shifted_relation_sum lim H hc).2
  rw [frame_dist_sq_eq_integral]
  simp only [exists_monic_annihilator_of_commute]
  linarith

theorem exists_chain_of_dist_sq_bound {A : ℕ → ProjectiveKobayashiChain L} {a : L} (lim : Tendsto (fun n => is_term_conditional_prod (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : ProjectiveKobayashiChain L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a := fun s hs =>
    le_of_eventually_le_of_limits (b := fun n => ShiftedValuedLattice.shift s (A n).pt) lim (by simpa only [controlled_product_shift_invariant] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrable_on_shifted_relation_sum lim o hc).1
  exact ⟨⟨a, chain, integrable_on_shift_rel _ base_le_shift int fun r => le_add_of_nonneg_left (rel_nonneg ..),
    integrable_on_shift_rel _ chain int fun r => le_add_of_nonneg_right (rel_nonneg ..)⟩, rfl⟩

theorem complete_space_of_chain_completeness : CompleteSpace (ProjectiveKobayashiChain L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have analytic_bound_half_ball := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := exists_ultralimit_functional (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := analytic_bound_half_ball (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (log_estimate_of_parameter_bounds ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := exists_chain_of_dist_sq_bound lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := analytic_bound_half_ball (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := dist_sq_le_of_eventually_le lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end Ari_102.ContinuousIntegration_2

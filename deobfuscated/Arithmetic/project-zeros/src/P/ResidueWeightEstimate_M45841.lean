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
  simp only [derivation_correction_formula, relation_shift]

theorem residue_weight_estimate (a a' b b' : L) : |rel a b - rel a' b'| ≤ is_term_conditional_prod a a' + is_term_conditional_prod b b' := by
  rw [derivation_correction_formula, derivation_correction_formula, abs_le]
  constructor <;> linarith [rel_triangle_1 a a' b, rel_triangle_1 a' b' b, rel_triangle_1 a' a b',
    rel_triangle_1 a b b', rel_nonneg a a', rel_nonneg a' a, rel_nonneg b b', rel_nonneg b' b]

private theorem integrable_on_shifted_relation_sum {A : ℕ → ProjectiveKobayashiChain L} {a : L}
    (lim : Tendsto (fun n => is_term_conditional_prod (A n).pt a) atTop (𝓝 0))
    (H : ProjectiveKobayashiChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(ProjectiveKobayashiChain.exists_monic_annihilator_of_commute H (A n) r + ProjectiveKobayashiChain.exists_monic_annihilator_of_commute (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * is_term_conditional_prod (A n).pt a := fun n r => by
    have h1 := residue_weight_estimate H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := residue_weight_estimate (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [controlled_product_self, controlled_product_shift_invariant, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, ProjectiveKobayashiChain.exists_monic_annihilator_of_commute, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine integrable_limit_of_eventual_bound (μ := volume.restrict (Ioi 0))
    (f := fun n r => ProjectiveKobayashiChain.exists_monic_annihilator_of_commute H (A n) r + ProjectiveKobayashiChain.exists_monic_annihilator_of_commute (A n) H r)
    (fun n => (ProjectiveKobayashiChain.integrable_on_positive_ray _ _).add (ProjectiveKobayashiChain.integrable_on_positive_ray _ _))
    (fun n r => add_nonneg (ProjectiveKobayashiChain.filtration_comparison_nonneg _ _ _) (ProjectiveKobayashiChain.filtration_comparison_nonneg _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [ProjectiveKobayashiChain.frame_dist_sq_eq_integral] at hn
  linarith

theorem dist_sq_le_of_eventually_le {A : ℕ → ProjectiveKobayashiChain L} {B : ProjectiveKobayashiChain L}
    (lim : Tendsto (fun n => is_term_conditional_prod (A n).pt B.pt) atTop (𝓝 0))
    (H : ProjectiveKobayashiChain L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [ProjectiveKobayashiChain.frame_dist_sq_eq_integral, ProjectiveKobayashiChain.exists_monic_annihilator_of_commute]
  linarith [(integrable_on_shifted_relation_sum lim H hc).2]

theorem exists_chain_of_dist_sq_bound {A : ℕ → ProjectiveKobayashiChain L} {a : L}
    (lim : Tendsto (fun n => is_term_conditional_prod (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : ProjectiveKobayashiChain L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    Con_101.le_of_eventually_le_of_limits (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [controlled_product_shift_invariant] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := integrable_on_shifted_relation_sum lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact ProjectiveKobayashiChain.integrable_on_shift_rel a ShiftedValuedLattice.base_le_shift hg
      fun r => le_add_of_nonneg_left (Con_101.rel_nonneg _ _)
  · exact ProjectiveKobayashiChain.integrable_on_shift_rel ShiftedValuedLattice.base ha hg
      fun r => le_add_of_nonneg_right (Con_101.rel_nonneg _ _)

theorem complete_space_of_chain_completeness : CompleteSpace (ProjectiveKobayashiChain L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := Con_101.exists_ultralimit_functional (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (ProjectiveKobayashiChain.log_estimate_of_parameter_bounds _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := exists_chain_of_dist_sq_bound (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := dist_sq_le_of_eventually_le hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end Ari_102.ContinuousIntegration_2

module
public import P.Core_M31343
public import P.IndicatorPairDecomposition_M52896
import P.MonotoneSetoidComap_M89919

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace configuration_space
variable {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_chain_and_filtration (hx : x.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) : (x.pull k).ProjectiveKobayashiChain ∧ (x.pull k).FiniteLeftContinuousFiltration (prime_measure_index.lie_100 k I) :=
  FiniteIntegration.pull_chain_and_filtration k h
theorem coordinate_functionals_comparison (h : Disjoint I I') (k' : ℕ) : Disjoint (prime_measure_index.lie_100 k I) (prime_measure_index.lie_100 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := FiniteIntegration.mem_coordinate_image_iff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := FiniteIntegration.mem_coordinate_image_iff.1 hb'
  obtain ⟨rfl, -⟩ := FiniteIntegration.evaluate_linear_data_injective e
  exact Finset.disjoint_left.1 h hn hn'
theorem pull_add_smul (x x' : configuration_space prime_measure_index) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [configuration_space.pull, configuration_space.add, ht]
  rfl

private theorem pull_eq_comap_of_pos {x : configuration_space prime_measure_index} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (prime_measure_index.approx k) (x t) := by
  simp only [configuration_space.pull, not_le.2 ht, ↓reduceIte]

private theorem annulus_bound_mono {J : Finset indexed_three_by_three_matrix} {y z : configuration_space indexed_three_by_three_matrix} (hy : y.ProjectiveKobayashiChain) {s : ℝ}
    (hs : s ≤ 0) (hz : z.ProjectiveKobayashiChain) (hzJ : z.FiniteLeftContinuousFiltration J) (t : ℝ) : y.relative_differential_annulus_bound J s ≤ z.relative_differential_annulus_bound J t := by
  rw [FiniteIntegration.annulus_bound_eq_integral_tuple hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [FiniteIntegration.annulus_bound_eq_integral_tuple hz ht]
  · exact (FiniteIntegration.filtration_eq_of_pos hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem pullbacks_agree_on_coordinates (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : agree_on_finset I x x') :
    agree_on_finset (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, blo_104⟩ := FiniteIntegration.pull_chain_and_filtration k hI
  obtain ⟨c', hJ'⟩ := FiniteIntegration.pull_chain_and_filtration k hI'
  refine ⟨blo_104, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (annulus_bound_mono c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (annulus_bound_mono c' ht c blo_104 s)
  rw [FiniteIntegration.filtration_eq_of_pos blo_104 hs, FiniteIntegration.filtration_eq_of_pos hJ' ht, pull_eq_comap_of_pos k hs, pull_eq_comap_of_pos k ht]
  have e := hc s t
  rw [FiniteIntegration.filtration_eq_of_pos hI hs, FiniteIntegration.filtration_eq_of_pos hI' ht] at e
  exact e.imp (fun e => FiniteIntegration.monotone_setoid_comap _ e) (fun e => FiniteIntegration.monotone_setoid_comap _ e)
theorem tendsto_pull_pairing (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : agree_on_finset I x x') :
    Tendsto (fun k => pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (pairing_eq_weighted_sum I x x')) :=
  FiniteIntegration.tendsto_pull_pairing hx hx' h.1 h.2.1
end configuration_space

theorem NormalizedMeasureModel.pullback_values_cauchy (m : NormalizedMeasureModel indexed_three_by_three_matrix) {x : configuration_space prime_measure_index} (hx : x.ProjectiveKobayashiChain) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := FiniteIntegration.finite_event_uniform_continuity m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, SizedAtLeastTwo.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have blo_104 : prime_measure_index.lie_100 k I ⊆ prime_measure_index.lie_100 n I := FiniteIntegration.lie_word_functional_mono_1 hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [FiniteIntegration.pull_eq_reindexed_family, FiniteIntegration.pull_eq_reindexed_family, dist_comm]
  refine lt_of_le_of_lt (hF (prime_measure_index.lie_100 n I) (prime_measure_index.approx k) (prime_measure_index.approx n)
    (FiniteIntegration.valuation_setoid_le_comap blo_104) (FiniteIntegration.valuation_setoid_le_comap subset_rfl)
    ((FiniteIntegration.approximation_error_le_card_div_pow hn blo_104).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem NormalizedMeasureModel.filtration_chain_convergence (m : NormalizedMeasureModel indexed_three_by_three_matrix) {I : Finset prime_measure_index} {g : Equiv.Perm (local_residue_space prime_measure_index)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (local_residue_space indexed_three_by_three_matrix), (∀ k, admissible_permutation (h k)) ∧
      ∀ x : configuration_space prime_measure_index, x.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := FiniteIntegration.permutation_bad_event_measure hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := FiniteIntegration.finite_event_uniform_continuity m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = FiniteIntegration.pullback_configuration (g.symm ∘ prime_measure_index.approx k) x := rfl
  rw [e₁, FiniteIntegration.pull_eq_reindexed_family, FiniteIntegration.pullback_configuration_move, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (prime_measure_index.lie_100 k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.exi_104 hg).2 _ _ (FiniteIntegration.valuation_setoid_le_comap subset_rfl hω)
  · exact FiniteIntegration.valuation_setoid_le_comap subset_rfl ((Renaming.exi_104 (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end Ari_102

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
  exact Finset.disjoint_left.1 h hn ((FiniteIntegration.evaluate_linear_data_injective e).1 ▸ hn')
theorem pull_add_smul (x x' : configuration_space prime_measure_index) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem pullbacks_agree_on_coordinates (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : agree_on_finset I x x') :
    agree_on_finset (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := FiniteIntegration.pull_chain_and_filtration k h.1
  obtain ⟨c', finset_condition_4⟩ := FiniteIntegration.pull_chain_and_filtration k h.2.1
  refine ⟨on, finset_condition_4, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [FiniteIntegration.annulus_bound_eq_integral_tuple c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [FiniteIntegration.annulus_bound_eq_integral_tuple c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [FiniteIntegration.filtration_eq_of_pos h.1 hs, FiniteIntegration.filtration_eq_of_pos h.2.1 ht] at this
  rw [FiniteIntegration.filtration_eq_of_pos on hs, FiniteIntegration.filtration_eq_of_pos finset_condition_4 ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => FiniteIntegration.monotone_setoid_comap _ le) fun le => FiniteIntegration.monotone_setoid_comap _ le
theorem tendsto_pull_pairing (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : agree_on_finset I x x') :
    Tendsto (fun k => pairing_eq_weighted_sum (prime_measure_index.lie_100 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (pairing_eq_weighted_sum I x x')) :=
  FiniteIntegration.tendsto_pull_pairing hx hx' h.1 h.2.1
end configuration_space

theorem NormalizedMeasureModel.pullback_values_cauchy (m : NormalizedMeasureModel indexed_three_by_three_matrix) {x : configuration_space prime_measure_index} (hx : x.ProjectiveKobayashiChain) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := FiniteIntegration.finite_event_uniform_continuity m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, SizedAtLeastTwo.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := FiniteIntegration.lie_word_functional_mono_1 le (subset_refl I)
  rw [dist_comm]
  exact (close (prime_measure_index.lie_100 k' I) _ _ (FiniteIntegration.valuation_setoid_le_comap sub) (FiniteIntegration.valuation_setoid_le_comap subset_rfl)
    ((FiniteIntegration.approximation_error_le_card_div_pow le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem NormalizedMeasureModel.filtration_chain_convergence (m : NormalizedMeasureModel indexed_three_by_three_matrix) {I : Finset prime_measure_index} {g : Equiv.Perm (local_residue_space prime_measure_index)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (local_residue_space indexed_three_by_three_matrix), (∀ k, admissible_permutation (h k)) ∧
      ∀ x : configuration_space prime_measure_index, x.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, exists_polynomial_lift_with_support, lim⟩ := FiniteIntegration.permutation_bad_event_measure hg
  refine ⟨h, fun k => ⟨_, exists_polynomial_lift_with_support k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := FiniteIntegration.finite_event_uniform_continuity m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := FiniteIntegration.valuation_setoid_le_comap (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, FiniteIntegration.pull_eq_reindexed_family k x, FiniteIntegration.pullback_configuration_move]
  exact (close (prime_measure_index.lie_100 k I) (g.symm ∘ prime_measure_index.approx k) _ (fun _ _ e => hg.exi_104.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((exists_polynomial_lift_with_support k).exi_104.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end Ari_102

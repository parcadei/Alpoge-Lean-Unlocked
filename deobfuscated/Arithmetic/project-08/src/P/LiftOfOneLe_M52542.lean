module

public import P.TransferPairSumEqCardSmul_M69044
import P.WindowEntryEq_M09112

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} [W.IsDense]

theorem PrimeLinearModel.lift_of_one_le (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {q : ReductionCompatible W (j + 1)}
    (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • exists_bounded_degree_map η l) (bounded_multiplier_of_cell_bounds W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.exists_square_decomposition_of_quartic]
  have le : l ≤ specialize_at_vanishing_parameter η l := by rw [specialize_at_vanishing_parameter]; nlinarith [h.eta_pos]
  refine FiniteAverages.lift_truncated_weight h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.degree_bound_le_smul_window μ).1, h.eta_lt_quarter])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.degree_bound_le_smul_window μ).2.1 e)), smul_eq_mul, mul_zero]
theorem PrimeLinearModel.exists_window_indicator_lift (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {q : ReductionCompatible W (j + 1)}
    (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) : ∃ G', O.Lift 1 (window_indicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, siegel_uniformization_1 L →
      dist (bounded_multiplier_of_cell_bounds W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.exists_square_decomposition_of_quartic])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := PrimeLinearModel.exists_lift_of_mean_square_convergence h hG (fun n => O.lift_of_one_le h hG hq (one_le n)) ((window_indicator_measurable_bounded_1 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => FiniteAverages.mean_square_window_le h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, FiniteAverages.dist_sq_eq_integral_sq_sub h hG (O.lift_of_one_le h hG hq hρ) hq' hL]
  exact FiniteAverages.mean_square_window_le h hρ
theorem PrimeLinearModel.Lift.lie_word_functional_of_index_bounds {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {G' : ReductionCompatible W (j + 1)}
    (hG' : O.Lift 1 (window_indicator η l) G') : Num_100 D η l (j + 1) G' := by
  refine ⟨hG'.equivariant_filtration_assignment_of_approx, fun β E hE => hG'.exists_adjoin_coeffs_of_valuation_cover h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.up_le_reduction_succ h hG'.equivariant_filtration_assignment_of_approx (by simpa using hG'.le)
      ((O.exists_successor_lift h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.unit_lift h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.mab_100 E hE using 1
    refine FiniteAverages.finset_sum_character_congr_1 fun i hi => congrArg (D.indicator_transform_at_six · _) (funext fun μ => ?_)
    rw [FiniteAverages.window_entry_eq (γ := window_indicator η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.paired_integrals_eq_diagonal h hG hE, h.window_indicator_moments.1]
    push_cast
    ring

end Ari_102.PrimeLocalAnalysis

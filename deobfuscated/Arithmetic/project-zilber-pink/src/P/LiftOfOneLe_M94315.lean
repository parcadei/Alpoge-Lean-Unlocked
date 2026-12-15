module

public import P.TransferPairSumEqCardSmul_M37220

import P.WindowEntryEq_M38452

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}
  [W.IsDense]

theorem PrimeLinearModel.lift_of_one_le (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
    {q : ReductionCompatible W (j + 1)} (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • exists_bounded_degree_map η l)
      (bounded_multiplier_of_cell_bounds W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.exists_quartic_decomposition]
  have hR : l ≤ (RationalSymplecticTransport η l : ℝ) := by
    rw [RationalSymplecticTransport, Real.coe_toNNReal _ (by unfold specialize_at_vanishing_parameter; nlinarith [h.eta_pos, h.exists_quartic_decomposition])]; unfold specialize_at_vanishing_parameter
    nlinarith [h.eta_pos, h.exists_quartic_decomposition]
  refine FiniteAverages.lift_truncated_weight h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(RationalSymplecticTransport η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.degree_bound_le_smul_window μ).1, h.eta_lt_quarter, h.eta_pos]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.degree_bound_le_smul_window μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem PrimeLinearModel.exists_window_indicator_lift (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
    {q : ReductionCompatible W (j + 1)} (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) :
    ∃ G', O.Lift 1 (window_indicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, siegel_uniformization_1 L →
      dist (bounded_multiplier_of_cell_bounds W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.exists_quartic_decomposition]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • exists_bounded_degree_map η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • bounded_multiplier_of_cell_bounds W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.lift_of_one_le h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - window_indicator η l μ) ^ 2 ∂rea_101 p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - window_indicator η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • window_indicator η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (FiniteAverages.mean_square_window_le h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := exists_lift_of_mean_square_convergence h hG lim (window_indicator_measurable_bounded_1 η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (FiniteAverages.dist_sq_eq_integral_sq_sub h hG (O.lift_of_one_le h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (FiniteAverages.mean_square_window_le h hρ)⟩

theorem PrimeLinearModel.Lift.lie_word_functional_of_index_bounds {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
    {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') : Num_100 D η l (j + 1) G' := by
  refine ⟨hG'.equivariant_filtration_assignment_of_approx, fun β E hE => hG'.exists_adjoin_coeffs_of_valuation_cover h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : coefficient_bound_of_algebraic_independence D η l j 1 (window_indicator η l) E = witt_lift_comparison D η l (j + 1) E := by
      refine finset_sum_character_congr_1 fun i hi => congrArg (D.indicator_transform_at_six · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [FiniteAverages.window_entry_eq (γ := window_indicator η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.mab_100 E hE
  · rw [hG'.paired_integrals_eq_diagonal h hG hE, h.window_indicator_moments.1]; push_cast; ring
  · exact hG.up_le_reduction_succ h hG'.equivariant_filtration_assignment_of_approx (by simpa using hG'.le)
      (by simpa using (lift_smul_up h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (unit_lift O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

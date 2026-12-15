module

public import P.FiltrationBreakpoints_M71507
import P.EnergyGapLePerturbedNormSq_M90292
import P.MulEqMapInvOfInvEq_M38668
import P.ScaledPairSumReindex_M61070
import P.BilinearFormConvexLifts_M49388
import P.LiftedFiltrationMono_M80197
import P.IndicatorTransformAtSix_M02152
import all P.NumberFieldCoordinateConditions_M73510

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101.PrimeWeights
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : ReductionCompatible W j} {O : PrimeLinearModel D η l G} {O' : PrimeLinearModel D η' l' G'}

private theorem lift_const_1 (O : PrimeLinearModel D η l G) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • reduction_compatible_succ G E := by
  convert (O.unit_lift h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem degree_bound_le_smul_window (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    exists_bounded_degree_map η' l' μ ≤ (RationalSymplecticTransport η' l' • window_indicator η l) μ := by
  by_cases mem : μ ∈ exists_group_factorization η l
  · have low : exists_bounded_degree_map η' l' μ ≤ RationalSymplecticTransport η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [window_indicator, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.degree_bound_le_smul_window μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem to_nnreal_le_transport (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : l.toNNReal ≤ RationalSymplecticTransport η l :=
  Real.toNNReal_le_toNNReal (by rw [specialize_at_vanishing_parameter]; nlinarith [h.eta_pos, h.exists_square_decomposition_of_quartic])

variable (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (hG : Num_100 D η l j G) (hG' : Num_100 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_common_number_field (O : PrimeLinearModel D η l G) {q' : ReductionCompatible W (j + 1)} (hq' : O'.Lift (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') q') :
    ∃ q, O.Lift (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') q ∧ Le q' q := by
  have hf := lift_const_1 O h hG l'.toNNReal
  have hf' := lift_const_1 O' h' hG' l'.toNNReal
  have hy := fun c => (O.lift_smul_up h hG c).equivariant_filtration_assignment_of_approx
  have hy' := fun c => (O'.lift_smul_up h' hG' c).equivariant_filtration_assignment_of_approx
  obtain ⟨q, hq, log_height_ratio_le⟩ := lift_of_reduction O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have valuation_eval_le_one : Le (reduction_compatible_succ G') (reduction_compatible_succ G) := reduction_succ_mono hG'.equivariant_filtration_assignment_of_approx.eqv (hG'.indicator_transform_le_smul h') hG.equivariant_filtration_assignment_of_approx.eqv le
  have g_mono_of_inseparable_residue_comparison : Le (G'.up (j + 1)) (G.up (j + 1)) := weighted_witt_coordinate_set_inclusion.lifted_filtration_mono j.le_succ le
  have eqv := energy_gap_eqv hf.equivariant_filtration_assignment_of_approx.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, order_of_energy_gap_le (s := (6 : ZMod p)) hq'.equivariant_filtration_assignment_of_approx (hy' (RationalSymplecticTransport η' l')) hq.equivariant_filtration_assignment_of_approx.eqv (hy (RationalSymplecticTransport η' l')) ?_⟩
  exact equivariant_factor_comparison (θ := exists_aeval_compatible_specialization η' l') (C := projective_residues p) (s := (6 : ZMod p)) (energy_gap_eqv hf'.equivariant_filtration_assignment_of_approx.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.scaled_pair_sum_of_lift h' hG' hE.exists_level_three_translate _ hE.alg_100 _ (fun v _ => (eqv v).exists_base_coordinates_of_galois_stable_line hE.snd) _)
    (fun E => energy_gap_mem_polar_cone hq'.equivariant_filtration_assignment_of_approx (hy' _) _) (fun E => energy_gap_mem_polar_cone hq.equivariant_filtration_assignment_of_approx (hy _) _)
    (fun E hE => weighted_witt_coordinate_set_inclusion.real_place_mem_polar_cone h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => log_height_ratio_le _ _ hE)
    (energy_gap_mono hf'.equivariant_filtration_assignment_of_approx (hy' _) hf.equivariant_filtration_assignment_of_approx.eqv (hy _).eqv (valuation_eval_le_one.smul _) (g_mono_of_inseparable_residue_comparison.smul _))

theorem comparison_family_bound (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) {G₁ group_eq q q' : ReductionCompatible W (j + 1)} (hG₁ : Num_100 D η l (j + 1) G₁)
    (step : compatible_reduction_step D η l G G₁ q) (step_neg_eq_sublevel : compatible_reduction_step D η' l' G' group_eq q') : Le group_eq G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', mab_100⟩ := step_neg_eq_sublevel
  obtain ⟨q'', hq'', le₁⟩ := exists_common_number_field h h' hG hG' le O hq'
  have exi_138 := lift.smul h hG (RationalSymplecticTransport η' l')
  have le₂ : Le q' fun E => RationalSymplecticTransport η' l' • G₁ E := le₁.trans hq'.equivariant_filtration_assignment_of_approx.eqv hq''.equivariant_filtration_assignment_of_approx exi_138.equivariant_filtration_assignment_of_approx.eqv
    (hq''.mono h hG exi_138 (mul_one _).ge fun μ hμ => degree_bound_le_smul_window h' sub hμ.1)
  have h_loc_13081 : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (bounded_multiplier_of_cell_bounds W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, siegel_uniformization_1 E → bounded_multiplier_of_cell_bounds W l'.toNNReal (fun E => (ρ * RationalSymplecticTransport η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.bounded_multiplier_smul h ((to_nnreal_le_transport h').trans (le_mul_of_one_le_left' hρ)) hE
      have equivariant_filtration_assignment_of_approx := equivariant_filtration_smul_1 hG₁.equivariant_filtration_assignment_of_approx (ρ * RationalSymplecticTransport η' l')
      refine le_congr_on_uniformizations (bounded_multiplier_mono (equivariant_filtration_smul_1 hq'.equivariant_filtration_assignment_of_approx ρ) equivariant_filtration_assignment_of_approx _ (O'.lift_of_one_le h' hG' hq' hρ).equivariant_filtration_assignment_of_approx
        ⟨equiv_bounded_multiplier equivariant_filtration_assignment_of_approx.eqv _, fun E hE => top E hE ▸ (hG₁.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine le_of_smul_le (Real.toNNReal_pos.2 (by linarith [h'.exists_square_decomposition_of_quartic] : 0 < l')).ne'
    (limit_le_add_card_mul (fun n => h_loc_13081 _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (mab_100 _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end Ari_102.Pri_101.PrimeWeights

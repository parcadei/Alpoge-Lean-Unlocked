module

public import P.FiltrationBreakpoints_M93973
import P.EnergyGapLePerturbedNormSq_M91336
import P.MulEqMapInvOfInvEq_M79704
import P.ScaledPairSumReindex_M17475
import P.BilinearFormConvexLifts_M24327
import P.LiftedFiltrationMono_M08120
import P.IndicatorTransformAtSix_M28240
import all P.NumberFieldCoordinateConditions_M37555

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : ReductionCompatible W j} {O : PrimeLinearModel D η l G} {O' : PrimeLinearModel D η' l' G'}

private theorem lift_const_1 (O : PrimeLinearModel D η l G) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l)
    (hG : Num_100 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • reduction_compatible_succ G E := by
  simpa [Pi.smul_def] using (O.unit_lift h hG).smul h hG c

private theorem degree_bound_le_smul_window (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : exists_bounded_degree_map η' l' μ ≤ (RationalSymplecticTransport η' l' • window_indicator η l) μ := by
  by_cases hA : μ ∈ exists_group_factorization η l
  · simp only [Pi.smul_apply, window_indicator, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.degree_bound_le_smul_window μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem to_nnreal_le_transport (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) : l.toNNReal ≤ RationalSymplecticTransport η l :=
  Real.toNNReal_le_toNNReal (by rw [specialize_at_vanishing_parameter]; nlinarith [h.eta_pos, h.exists_quartic_decomposition])

variable (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (hG : Num_100 D η l j G)
  (hG' : Num_100 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_common_number_field (O : PrimeLinearModel D η l G) {q' : ReductionCompatible W (j + 1)}
    (hq' : O'.Lift (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') q') : ∃ q, O.Lift (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := lift_const_1 O h hG c
  have hx' := lift_const_1 O' h' hG' c
  have y := (O.lift_smul_up h hG c).equivariant_filtration_assignment_of_approx
  have y' := (O'.lift_smul_up h' hG' c).equivariant_filtration_assignment_of_approx
  have r := (O.lift_smul_up h hG (RationalSymplecticTransport η' l')).equivariant_filtration_assignment_of_approx
  have r' := (O'.lift_smul_up h' hG' (RationalSymplecticTransport η' l')).equivariant_filtration_assignment_of_approx
  obtain ⟨q, hq, weierstrass_coordinate_data⟩ := lift_of_reduction O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, order_of_energy_gap_le hq'.equivariant_filtration_assignment_of_approx r' hq.equivariant_filtration_assignment_of_approx.eqv r (equivariant_factor_comparison
    (fun v => energy_gap_eqv hx'.equivariant_filtration_assignment_of_approx.eqv y'.eqv v) (fun v => energy_gap_eqv hx.equivariant_filtration_assignment_of_approx.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => energy_gap_mem_polar_cone hq'.equivariant_filtration_assignment_of_approx r' _) (fun E => energy_gap_mem_polar_cone hq.equivariant_filtration_assignment_of_approx r _)
    (fun E => weighted_witt_coordinate_set_inclusion.real_place_mem_polar_cone h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => weierstrass_coordinate_data (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => energy_gap_mono hx'.equivariant_filtration_assignment_of_approx y' hx.equivariant_filtration_assignment_of_approx.eqv
      y.eqv ((reduction_succ_mono hG'.equivariant_filtration_assignment_of_approx.eqv (hG'.indicator_transform_le_smul h') hG.equivariant_filtration_assignment_of_approx.eqv le).smul c)
      ((weighted_witt_coordinate_set_inclusion.lifted_filtration_mono j.le_succ le).smul c) v)⟩
  exact hx'.scaled_pair_sum_of_lift h' hG' (E₁ := fun ω => (E ω).1) hE.exists_level_three_translate _ hE.alg_100 _
    (fun v _ => (energy_gap_eqv hx.equivariant_filtration_assignment_of_approx.eqv y.eqv v).exists_base_coordinates_of_galois_stable_line hE.snd) _

theorem comparison_family_bound (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) {G₁ group_eq q q' : ReductionCompatible W (j + 1)}
    (hG₁ : Num_100 D η l (j + 1) G₁) (step : compatible_reduction_step D η l G G₁ q) (step_neg_eq_sublevel : compatible_reduction_step D η' l' G' group_eq q') :
    Le group_eq G₁ := by
  obtain ⟨O, h_arg_4360, -, -⟩ := step
  obtain ⟨O', -, hq', h_loc_17569⟩ := step_neg_eq_sublevel
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.exists_quartic_decomposition]
  obtain ⟨q₂, hq₂, le₂⟩ := exists_common_number_field h h' hG hG' le O hq'
  have top := h_arg_4360.smul h hG (RationalSymplecticTransport η' l')
  have below : Le q' fun E => RationalSymplecticTransport η' l' • G₁ E := le₂.trans hq'.equivariant_filtration_assignment_of_approx.eqv hq₂.equivariant_filtration_assignment_of_approx top.equivariant_filtration_assignment_of_approx.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => degree_bound_le_smul_window h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have theta_addition_condition_of_plane_curve : ∀ n, Le (bounded_multiplier_of_cell_bounds W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := equivariant_filtration_smul_1 hG₁.equivariant_filtration_assignment_of_approx (ρ n * RationalSymplecticTransport η' l')
    have hc : c ≤ ρ n * RationalSymplecticTransport η' l' := (to_nnreal_le_transport h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : siegel_uniformization_1 E) => hG₁.bounded_multiplier_smul h hc hE
    refine le_congr_on_uniformizations (bounded_multiplier_mono (equivariant_filtration_smul_1 hq'.equivariant_filtration_assignment_of_approx _) hy c
      (O'.lift_of_one_le h' hG' hq' (one_le n)).equivariant_filtration_assignment_of_approx
      ⟨equiv_bounded_multiplier hy.eqv c, fun E hE => (eq E hE).symm ▸ (equivariant_filtration_smul_1 hG₁.equivariant_filtration_assignment_of_approx c).preserved_under_nonneg_shift E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine le_of_smul_le (Real.toNNReal_pos.2 hl).ne' (limit_le_add_card_mul theta_addition_condition_of_plane_curve fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((h_loc_17569 _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights

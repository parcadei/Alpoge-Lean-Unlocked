module

public import P.WeightedFiltrationTransfer_M34042
import P.ExistsEndomorphismEventuallyCongruent_M68785

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem CompatibleProjectiveFiltrations.normalized_filtration_measure_bound (hM : M.paired_integrals_eq_diagonal = 1) {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : Fin_101.{0} K) (φ : M.toint_102.Hom M'.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M') (φ.app Unit A) = Fin_101.eta_100 A) (L' : OnePoint K → BoundedLieFiltration M'),
      CompatibleProjectiveFiltrations p L' ∧ one_point_filtration_condition p L' ∧ (∀ s, dist (L' (exists_intermediate_field_with_indep_generators p s)) (Fin_101.map_mem_cone_of_maps_generators φ hφ (L (exists_intermediate_field_with_indep_generators p s))) ≤ ε) ∧
      ∀ y, filtration_family_condition L y → filtration_family_condition L' (Fin_101.map_mem_cone_of_maps_generators φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := ModularMatrixActions.chart_power_bound_pos (p := p) i₀
  have h0 : ModularMatrixActions.differential_bound_of_chart_power p i₀ 0 < ε := by simpa [ModularMatrixActions.differential_bound_of_chart_power, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := ModularMatrixActions.exists_endomorphism_eventually_congruent (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (ModularMatrixActions.chart_power_measure_bound hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        ModularMatrixActions.integral_zero_set_tail_bound (w · |>.le) (ModularMatrixActions.chart_power_bound_succ_le i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end Ari_102.PrimeLocalAnalysis

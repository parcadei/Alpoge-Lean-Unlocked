module

public import P.TransferPairSumEqCardSmul_M37220

import P.ExistsDisjointReindexing_M16398
import P.ExistsCommonExceptionalInteger_M61145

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

theorem PrimeLinearModel.exists_indicator_lift (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : exists_group_factorization η l ⊆ S) {x : ReductionCompatible W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q ∧ ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
      mat_100 W (exists_aeval_compatible_specialization η l)
              (real_place_factor p (projective_residues p) (scaled_pair_sum x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        scaled_pair_sum q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨h_arg_3299, h_arg_7021, hb⟩ := PrimeIndexedMeasures.exists_fundamental_interval_bounds h
  obtain ⟨g, hg⟩ := PrimeIndexedMeasures.algebraic_dependence_over_adjoin (j := j) h
  have hu := PrimeIndexedMeasures.has_100 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := PrimeIndexedMeasures.exists_ultralimit_functional h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := PrimeIndexedMeasures.uniformization_reindex_1 g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := siegel_uniformization_1.weight_three_modular_form_comparison h₀ hE
  have hG' := (PrimeIndexedMeasures.equivariant_filtration_up_succ h hG).eqv.smul
  have hF : bou_100 (PrimeIndexedMeasures.prime_power_residue_family p j 0) (filtration_level_condition_bounded_filtration_map (PrimeIndexedMeasures.prime_power_residue_family p j 0) Φ) :=
    Had_100.proj_mem ((box_cone_and_is_closed_of_bounded_parameters _).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters _).2) Φ
  have hl := hq.lift_projective_direction h hG h₀ _ (PrimeIndexedMeasures.prime_power_matrix_is_unit h) (6 : ZMod p)
    (show admissible_ray_of_local_bounds p 0 (PrimeIndexedMeasures.commuting_span_involution_bound j (6 : ZMod p)) = 6 * admissible_ray_of_local_bounds p 0 1 by
      rw [PrimeIndexedMeasures.digit_zero_one, mul_one]; exact PrimeIndexedMeasures.reduce_lift_eq 6)
  rw [← IntegrablePrimeWeights.pair_sum_reindex hq.equivariant_filtration_assignment_of_approx.eqv (hG' _) h₀, ← hl, hg.linear_map_of_spanning_kernel, hg.eval_even_forms_eq_residue_family,
    (equivariant_extension_spec (uniform_pair_iff.1 (uniform_pair_iff.1 PrimeIndexedMeasures.uniform_observable_of_uniform_pair).1).1 hF).2]
  rw [show scaled_pair_sum x _ (prime_power_lift_condition_reindex σ _) (prime_power_lift_condition_reindex σ _) = fun v => σ • scaled_pair_sum x _ _ _ v from
    funext fun v => (IntegrablePrimeWeights.pair_sum_reindex hx.equivariant_filtration_assignment_of_approx.eqv (hG' _) h₀ σ v).symm, ← smul_real_place_factor,
    ← smul_local_average _ (bou_100.parameter_condition_of_local hu.fix (uniform_pair_iff.1 PrimeIndexedMeasures.uniform_observable_of_uniform_pair).1.1),
    hΦ.cut (hΦ.exists_base_coordinates_of_galois_stable_line h hG), MetricCone.binary_sum_comm, ← hΦ.split h hG]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

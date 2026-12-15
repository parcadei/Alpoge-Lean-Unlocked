module

public import P.Core_M45358
import P.EquivariantPeriodMap_M47456

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearModel
variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
variable {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}
include h hG
theorem Lift.transfer_invariant_coordinate_pair (hq : O.Lift ϱ γ q) (g : fib_100 p j) (s) :
    fiber_weight_condition_1 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s) ∧
    O.transfer_invariant_valuation_predicate (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s) =
      O.Z.F γ (projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) s) ⊞₂ ϱ • (O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g 1)) := by
  obtain ⟨mem, transfer_invariant_valuation_predicate⟩ := IntegrablePrimeWeights.lift_fiber_transfer_formula h hG hq g s
  exact ⟨mem, transfer_invariant_valuation_predicate⟩
theorem Lift.transfer_pair_sum_eq_card_smul (hq : O.Lift ϱ γ q) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.transfer_invariant_valuation_predicate (real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g 1)) ⊞₂
        real_place_factor p C (fun v => O.Z.F γ (projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) v)) s :=
  (IntegrablePrimeWeights.fibre_difference_transfer h hG hq g C s).2.trans (binary_sum_comm _ _)
variable {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.scaled_pair_sum_of_lift (hq : O.Lift ϱ γ q) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, bou_100 Z (y v)) (s) :
    real_place_factor p C (fun v => scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ real_place_factor p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := IntegrablePrimeWeights.exists_residue_reindexing hE int_109
  have move := IntegrablePrimeWeights.pair_sum_reindex hq.equivariant_filtration_assignment_of_approx.eqv (IntegrablePrimeWeights.lift_smul_up O h hG ϱ).equivariant_filtration_assignment_of_approx.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [smul_box_add, smul_real_place_factor, move, e₁, e₂]
  exact IntegrablePrimeWeights.split h hG hq C (fun v wed_100 => ⟨I, ((hy v wed_100).smul σ).supported_on_of_depends_on hI, off⟩) s
theorem Lift.residue_measure_average_identity (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ ⊞₂ projective_average_term D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, mem_polar_cone_1 (real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • observable_family_value W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing hE
  have hy := IntegrablePrimeWeights.lift_smul_up O h hG ϱ
  refine (uniformization_coefficient_estimate h hq.frame_vanishing_and_independence hq.equivariant_filtration_assignment_of_approx.eqv hy.equivariant_filtration_assignment_of_approx.eqv hq.mab_100 hy.mab_100 hE C s).2 (le_of_eq ?_) h3 hs
  rw [← IntegrablePrimeWeights.local_integrality_smul σ, smul_real_place_factor]
  simp only [IntegrablePrimeWeights.pair_sum_reindex hq.equivariant_filtration_assignment_of_approx.eqv hy.equivariant_filtration_assignment_of_approx.eqv hE σ, e₁, e₂]
  rw [IntegrablePrimeWeights.real_place_factor_sq h hG hq, (exists_integrable_majorant C).choose_spec.2.2 _ O.Z _ _ (IntegrablePrimeWeights.linear_independent_reduced_pair 1) γ hq.frame_vanishing_and_independence, O.exists_computable_theta_level h hG]
theorem Lift.scaled_reduction_bound {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ C.card * α) (s) :
    let EquivariantPeriodMap : ℝ≥0 → ReductionCompatible W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_pair_sum (EquivariantPeriodMap α) (G.up (j + 1)) E₁ E₂ v
    isi_100 (real_place_factor p C x s) ^ 2 = C.card ^ 2 * isi_100 (x s) ^ 2 - 2 * C.card * α * lo η l * (specialize_at_vanishing_parameter η l - lo η l) +
      (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (real_place_factor p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • real_place_factor p C x s) (scaled_pair_sum (EquivariantPeriodMap (α - (C.card : ℝ≥0)⁻¹)) (EquivariantPeriodMap (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / C.card := by
  intro EquivariantPeriodMap c x
  obtain ⟨σ, e₁, e₂⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing hE
  have eqv : ∀ α, Eqv (EquivariantPeriodMap α) := fun α g E u => by
    simp only [EquivariantPeriodMap, smul_box_add, smul_comm g, IntegrablePrimeWeights.up_succ_equiv h hG g E u, hG'.equivariant_filtration_assignment_of_approx.eqv g E u]
  have move : IntegrablePrimeWeights.fiber_difference_values (fun E => c • EquivariantPeriodMap α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, IntegrablePrimeWeights.pair_sum_reindex (eqv α) (IntegrablePrimeWeights.up_succ_equiv h hG) hE σ, e₁, e₂]
    exact (smul_metric_cone_box _ _ _).symm
  have last : ∀ a b, IntegrablePrimeWeights.fiber_difference_values (EquivariantPeriodMap a) (EquivariantPeriodMap b) 1 s = σ • scaled_pair_sum (EquivariantPeriodMap a) (EquivariantPeriodMap b) E₁ E₂ s := fun a b => by
    rw [IntegrablePrimeWeights.pair_sum_reindex (eqv a) (eqv b) hE σ, e₁, e₂]
  have log_height_ratio_le := IntegrablePrimeWeights.fiber_mass_of_card_bound h hG hG' hα 1 C hk s
  dsimp only at log_height_ratio_le
  rwa [move, last, ← smul_real_place_factor, IntegrablePrimeWeights.local_integrality_smul, IntegrablePrimeWeights.local_integrality_smul, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at log_height_ratio_le
set_option linter.unusedVariables false in
theorem Lift.lift_cardinality_estimate (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := scaled_pair_sum q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) E₁ E₂
    dist (real_place_factor p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing hE
  rw [← dist_smul σ, smul_comm σ, smul_real_place_factor]
  simp only [Φ, IntegrablePrimeWeights.pair_sum_reindex hq.equivariant_filtration_assignment_of_approx.eqv (IntegrablePrimeWeights.lift_smul_up O h hG _).equivariant_filtration_assignment_of_approx.eqv hE σ, e₁, e₂]
  exact IntegrablePrimeWeights.fiber_transport_estimate h hG hq 1 C s
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis

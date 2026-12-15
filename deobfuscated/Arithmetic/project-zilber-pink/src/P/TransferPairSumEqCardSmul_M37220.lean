module

public import P.Core_M67837

import P.EquivariantPeriodMap_M20239

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (smul)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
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

namespace PrimeLinearModel

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)

variable {ϱ h_loc_11591 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ReductionCompatible W (j + 1)}

include h hG

theorem Lift.transfer_invariant_coordinate_pair (hq : O.Lift ϱ γ q) (g : fib_100 p j) (s) :
    fiber_weight_condition_1 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s) ∧
    O.transfer_invariant_valuation_predicate (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s) =
      O.Z.F γ (projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) s) ⊞₂
        ϱ • (O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g 1)) :=
  IntegrablePrimeWeights.lift_fiber_transfer_formula h hG hq g s

theorem Lift.transfer_pair_sum_eq_card_smul (hq : O.Lift ϱ γ q) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.transfer_invariant_valuation_predicate (real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (exists_fraction_of_adjoin_eq g 0) ⊞₂ O.G' (exists_fraction_of_adjoin_eq g 1)) ⊞₂
        real_place_factor p C (fun v => O.Z.F γ (projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) v)) s := by
  rw [binary_sum_comm]
  exact (IntegrablePrimeWeights.fibre_difference_transfer h hG hq g C s).2

variable {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem smul_scaled_pair_sum (hq : O.Lift ϱ γ q) {σ : residue_coordinate_space} (h1 : prime_power_lift_condition_reindex σ E₁ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0))
    (h2 : prime_power_lift_condition_reindex σ E₂ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1)) (v) :
    σ • scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      IntegrablePrimeWeights.fiber_difference_values q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [IntegrablePrimeWeights.pair_sum_reindex hq.equivariant_filtration_assignment_of_approx.eqv (lift_smul_up h hG O ϱ).equivariant_filtration_assignment_of_approx.eqv hE σ v, h1, h2]

theorem Lift.scaled_pair_sum_of_lift (hq : O.Lift ϱ γ q) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : Indep (exi_114 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, bou_100 Z (y v)) (s) :
    real_place_factor p C (fun v => scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ real_place_factor p C y s := by
  obtain ⟨σ, h1, h2, I, hI, h_loc_4218⟩ := IntegrablePrimeWeights.exists_residue_reindexing hE int_109
  have hoff : ∀ v ∈ C, prime_level_condition_1 p j (σ • y v) := fun v wed_100 =>
    ⟨I, bou_100.supported_on_of_depends_on (bou_100.smul (hy v wed_100) σ) hI, h_loc_4218⟩
  apply MulAction.injective σ
  dsimp only
  rw [smul_real_place_factor, smul_box_add, smul_real_place_factor, smul_real_place_factor]
  simp only [smul_box_add, smul_scaled_pair_sum h hG hE hq h1 h2]
  exact IntegrablePrimeWeights.split h hG hq C hoff s

theorem Lift.residue_measure_average_identity (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ ⊞₂
        projective_average_term D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, mem_polar_cone_1 (real_place_factor p C (scaled_pair_sum q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • observable_family_value W (j + 1) ![E₁, E₂]) := by
  have hy := lift_smul_up h hG O ϱ
  refine (uniformization_coefficient_estimate h hq.frame_vanishing_and_independence hq.equivariant_filtration_assignment_of_approx.eqv hy.equivariant_filtration_assignment_of_approx.eqv hq.mab_100 hy.mab_100 hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing hE
  have hc := (exists_integrable_majorant C).choose_spec.2.2 _ O.Z _ _
    (IntegrablePrimeWeights.linear_independent_reduced_pair (1 : fib_100 p j)) γ hq.frame_vanishing_and_independence s
  rw [exists_computable_theta_level O h hG] at hc
  rw [← IntegrablePrimeWeights.local_integrality_smul σ, smul_real_place_factor, funext (smul_scaled_pair_sum h hG hE hq h1 h2),
    IntegrablePrimeWeights.real_place_factor_sq h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.scaled_reduction_bound {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ C.card * α) (s) :
    let EquivariantPeriodMap : ℝ≥0 → ReductionCompatible W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • scaled_pair_sum (EquivariantPeriodMap α) (G.up (j + 1)) E₁ E₂ v
    isi_100 (real_place_factor p C x s) ^ 2 =
      C.card ^ 2 * isi_100 (x s) ^ 2 - 2 * C.card * α * lo η l * (specialize_at_vanishing_parameter η l - lo η l) +
      (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (real_place_factor p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • real_place_factor p C x s)
      (scaled_pair_sum (EquivariantPeriodMap (α - (C.card : ℝ≥0)⁻¹)) (EquivariantPeriodMap (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / C.card := by
  intro EquivariantPeriodMap c x
  obtain ⟨σ, h1, h2⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing (j := j) hE
  have integral_finset : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have h_loc_16674 := (lift_smul_up h hG O c).equivariant_filtration_assignment_of_approx.eqv
  have eA := ((IntegrablePrimeWeights.window_indicator_lift h hG hG' hα).smul h hG c).equivariant_filtration_assignment_of_approx.eqv
  have hx : ∀ v, σ • x v = IntegrablePrimeWeights.fiber_difference_values (fun E => c • IntegrablePrimeWeights.EquivariantPeriodMap G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = scaled_pair_sum _ _ (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1)) v
    rw [← h1, ← h2, ← IntegrablePrimeWeights.pair_sum_reindex eA h_loc_16674 hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, scaled_pair_sum, smul_metric_cone_box, EquivariantPeriodMap]
  have hH : σ • real_place_factor p C x s = real_place_factor p C (IntegrablePrimeWeights.fiber_difference_values (fun E => c • IntegrablePrimeWeights.EquivariantPeriodMap G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [smul_real_place_factor, funext hx]
  obtain ⟨complex_linear_part_basis, antilinear_part_eq, aeval_tower_eq_eval_map⟩ := IntegrablePrimeWeights.fiber_mass_of_card_bound h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← IntegrablePrimeWeights.local_integrality_smul σ (real_place_factor p C x s), hH, ← IntegrablePrimeWeights.local_integrality_smul σ (x s), hx]; exact complex_linear_part_basis
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact antilinear_part_eq
  · rw [← dist_smul σ, smul_comm σ _ (real_place_factor p C x s), hH,
      IntegrablePrimeWeights.pair_sum_reindex (IntegrablePrimeWeights.window_indicator_lift h hG hG' (tsub_le_self.trans hα)).equivariant_filtration_assignment_of_approx.eqv
        (IntegrablePrimeWeights.window_indicator_lift h hG hG' integral_finset).equivariant_filtration_assignment_of_approx.eqv hE σ s, h1, h2]
    exact aeval_tower_eq_eval_map

set_option linter.unusedVariables false in
theorem Lift.lift_cardinality_estimate (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := scaled_pair_sum q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) E₁ E₂
    dist (real_place_factor p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing (j := j) hE
  have hΦ := smul_scaled_pair_sum h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, smul_real_place_factor, funext hΦ, hΦ]
  exact IntegrablePrimeWeights.fiber_transport_estimate h hG hq 1 C s

end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

module
public import P.WeightedIrreducibilityBounds_M47776
public import P.ExistsIterateCloseToConstant_M15952
import P.LinearCombinationOne_M85837

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] {η l : ℝ}

def reduction_pair_map {n : ℕ} (x y : ReductionCompatible W n) (X Y : characteristic_locus → ZMod (p ^ n)) : OnePoint (padic_matrix_set_transform p) → W.M.F :=
  theta_triple_profile (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def residue_endpoint_data {n : ℕ} (x y : ReductionCompatible W n) (X Y : characteristic_locus → ZMod (p ^ n)) : OnePoint (padic_matrix_set_transform p) → W.M.F :=
  theta_triple_profile (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def paired_residue_value_1 {n : ℕ} (x y : ReductionCompatible W n) (X Y : characteristic_locus → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem theta_triple_profile_smul (σ : residue_coordinate_space) (a b c : W.M.F) (v : OnePoint (padic_matrix_set_transform p)) :
    σ • theta_triple_profile a b c v = theta_triple_profile (σ • a) (σ • b) (σ • c) v := by
  unfold theta_triple_profile; split_ifs <;> rfl
theorem prime_local_elimination (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (j : ℕ)
    {X Y : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 X Y)) :
    let x := ReductionCompatible.mul (lo η l).toNNReal (L.G (j + 1))
    let y := ReductionCompatible.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    linear_relation_space p (projective_residue_finset p) (reduction_pair_map x y X Y) = linear_relation_space p (projective_residue_finset p) (residue_endpoint_data x y X Y) ∧
      ∀ s : ZMod p, dist (finite_point_modification p (projective_residue_finset p) (reduction_pair_map x y X Y) (exists_intermediate_field_with_indep_generators p s)) (paired_residue_value_1 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  intro x y
  obtain ⟨O, continuous_matrix_eq, -⟩ := L.step j
  have hG := L.good j
  have hq := continuous_matrix_eq.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := PrimeIndexedMeasures.uniformization_reindex_1 (1 : fib_100 p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := siegel_uniformization_1.weight_three_modular_form_comparison hP hE
  have hy (E) (hle_121 : siegel_uniformization_1 E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (prime_power_lift_condition_reindex σ E) := by
    rw [smul_comm, IntegrablePrimeWeights.up_succ_equiv h hG σ E hle_121]
  have uS (s) := (uniformization_projective_transform (p := p) hP s).1
  have uXY : siegel_uniformization_1 fun ω => PrimeResidueArithmetic.residue_coordinate_1 p j ω + PrimeResidueArithmetic.split_variable_equiv p j ω := (hP.siegel_uniformization_add_right_function id).exists_level_three_translate
  refine ⟨PrimeResidueArithmetic.linear_relation_space_congr fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := PrimeResidueArithmetic.compatible_reduction_succ h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := PrimeResidueArithmetic.lift_at_projective_point h hG hq (Or.inl hs)
    obtain ⟨evr_100, blm_100⟩ := PrimeResidueArithmetic.residue_frame_reduction h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.valuation_transfer_injective h hG a1 evr_100 (a2.trans blm_100.symm))
  all_goals
    simp only [PrimeResidueArithmetic.smul_finite_point_modification_1, theta_triple_profile_smul, smul_box_add, IntegrablePrimeWeights.fiber_difference_values, scaled_pair_sum, hq.equivariant_filtration_assignment_of_approx.eqv σ _ hP.exists_level_three_translate,
      hq.equivariant_filtration_assignment_of_approx.eqv σ _ hP.snd, hy _ hP.snd, hq.equivariant_filtration_assignment_of_approx.eqv σ _ uXY, hq.equivariant_filtration_assignment_of_approx.eqv σ _ (uS _).exists_level_three_translate,
      hy _ (uS _).snd] at this
    exact this
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101

module
public import P.WeightedIrreducibilityBounds_M30832
public import P.ExistsIterateCloseToConstant_M26719
import P.LinearCombinationOne_M68175

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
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
  unfold theta_triple_profile
  split_ifs <;> rfl

theorem prime_local_elimination (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (j : ℕ) {X Y : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 X Y)) :
    let x := ReductionCompatible.mul (lo η l).toNNReal (L.G (j + 1))
    let y := ReductionCompatible.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    linear_relation_space p (projective_residue_finset p) (reduction_pair_map x y X Y) = linear_relation_space p (projective_residue_finset p) (residue_endpoint_data x y X Y) ∧
      ∀ s : ZMod p, dist (finite_point_modification p (projective_residue_finset p) (reduction_pair_map x y X Y) (exists_intermediate_field_with_indep_generators p s)) (paired_residue_value_1 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • window_indicator η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.equivariant_filtration_assignment_of_approx.eqv
  have specialize_coefficients : Eqv y := (O.lift_smul_up h hG _).equivariant_filtration_assignment_of_approx.eqv
  obtain ⟨σ, residue_coordinate_1, split_variable_equiv⟩ := IntegrablePrimeWeights.exists_disjoint_reindexing hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => PrimeResidueArithmetic.residue_coordinate_1 p j ω + c * PrimeResidueArithmetic.split_variable_equiv p j ω := fun c => by
    rw [ex σ _ (hE.siegel_uniformization_add_right_function (c * ·)).exists_level_three_translate, PrimeResidueArithmetic.residue_coordinate_1, PrimeResidueArithmetic.split_variable_equiv, ← residue_coordinate_1, ← split_variable_equiv]
    rfl
  have h_loc_12865 := sum 1
  simp only [one_mul] at h_loc_12865
  refine ⟨PrimeResidueArithmetic.linear_relation_space_congr fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨mem_regular_away_iff, h_loc_20987⟩ := PrimeResidueArithmetic.lift_at_projective_point h hG hx (.inl hs)
    obtain ⟨h_mem_290, h_arg_6061⟩ := PrimeResidueArithmetic.residue_frame_reduction h hG hx (.inl hs)
    simp only [PrimeResidueArithmetic.smul_finite_point_modification_1, reduction_pair_map, residue_endpoint_data, theta_triple_profile_smul, smul_box_add, ex σ _ hE.exists_level_three_translate, ex σ _ hE.snd, specialize_coefficients σ _ hE.snd, h_loc_12865, residue_coordinate_1, split_variable_equiv]
    exact O.valuation_transfer_injective h hG mem_regular_away_iff h_mem_290 (h_loc_20987.trans h_arg_6061.symm)
  · rw [← dist_smul σ]
    simp only [PrimeResidueArithmetic.smul_finite_point_modification_1, reduction_pair_map, paired_residue_value_1, theta_triple_profile_smul, smul_box_add, ex σ _ hE.exists_level_three_translate, ex σ _ hE.snd, specialize_coefficients σ _ hE.snd, h_loc_12865, sum, residue_coordinate_1, split_variable_equiv]
    exact PrimeResidueArithmetic.compatible_reduction_succ h hG hx s

end Ari_102.Pri_101

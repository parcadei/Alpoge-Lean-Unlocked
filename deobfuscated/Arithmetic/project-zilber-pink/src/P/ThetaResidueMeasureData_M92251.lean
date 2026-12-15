module
public import P.PrimeMeasureFiniteSetBound_M01968
public import P.ScaledPairSumBound_M49126
public import P.PrimeIdealExtensionStep_M05155
public import P.NonemptyClosedConvexClosedBall_M39319
public import P.UniformProjectiveSubsetEstimate_M87024
public import P.ResiduePairLift_M41975

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

open Classical in
def projective_residue_set (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (coprime_plane_polynomial_conditions.bal_100 p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))

def padic_residue_locus (p H' k : ℕ) [Fact p.Prime] : Set (OnePoint (padic_matrix_set_transform p)) :=
  {s | ∃ c : ZMod p, s = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (c : OnePoint (ZMod p)) ∧ c ∉ coprime_plane_polynomial_conditions.bal_100 p H' k ∧ c ≠ 0}

def residue_projective_point (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup residue_coordinate_space) (x : (Bool × Fin H') × G) : OnePoint (padic_matrix_set_transform p) :=
  exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def theta_pair_observable (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136

def theta_level_weight (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (t e : ℝ) (Y N' H' : ℕ)
    (I₀ : Finset prime_measure_index) (G : Subgroup residue_coordinate_space) (x : (Bool × Fin H') × G) : W.M.F :=
  t.toNNReal • ((theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W (integer_residue_observable Y N' (coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' x.1))) ⊞₂
    (1 / 2 + e.toNNReal) • ((x.2 : residue_coordinate_space) • finite_coordinate_element W I₀))

def theta_measure_bound (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (n : ℕ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : scalar_extension_condition_1 p W.M)
    (s : OnePoint (padic_matrix_set_transform p)) (w : scalar_extension_condition_1 p W.M) : ℝ :=
  TranscendentalParameter.estimate_of_single_depth_weight s (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136
    (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) s)) w - t * matrix_family_bilinear_form β w

structure ThetaResidueMeasureData_1 (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (n : ℕ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset prime_measure_index) (G : Subgroup residue_coordinate_space) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η h_loc_230 ζ : ℝ) where
  hw : pri_102
  hyps : PositiveScaleParameters t lam e S k i₀ n om
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)
  T : ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om (projective_residue_set p H' k) ε₁ δ'
  prime_measure_eq_3 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  measure_upper_bound : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + 1 ≤ M
  local_measure_eq : ∀ v : ℤ, isi_100 (witt_lift_matrix_condition W (integer_residue_observable Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : theta_measure_condition OrthogonalMatrixSplitting n I₀ ![h_arg_9710, h_arg_7136] h_loc_230 (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ (integer_residue_observable Y N' v) (integer_residue_observable Y N' (v + p)) η)
  prime_measure_eq_2 : Y ≤ p
  measure_bound_1 : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  prime_measure_eq : 4 * H' + k ≤ p
  prime_measure_eq_4 : 3 ≤ k
  prime_condition_of_integral_matrix : k * t ≤ p
  hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀
  hpr : ∀ s : ZMod p, dist (Lift.subgroup_average G (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W I₀))
    (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W I₀)) ≤ h_loc_230
  hη : 0 ≤ η
  parameter_pos_1 : 0 ≤ h_loc_230
  prime_measure_bound_7 : h_loc_230 + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  prime_bound_le : 0 ≤ δ
  parameter_le : 0 ≤ δ'
  prime_measure_eq_1 : 0 ≤ ζ
  measure_consistency : 0 < H'

end com_125

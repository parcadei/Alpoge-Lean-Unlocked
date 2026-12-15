module
public import P.ResidueBasisLifts_M63130

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GeneralPosition_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

open Classical in
def projective_residue_set {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def padic_residue_locus (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (padic_matrix_set_transform p)) :=
  {s | ∃ c : ZMod p, s = exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def residue_projective_point (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup residue_coordinate_space) (x : Θ × G) : OnePoint (padic_matrix_set_transform p) :=
  exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def theta_level_weight (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset prime_measure_index)
    (G : Subgroup residue_coordinate_space) {Θ : Type} (lv : Θ → characteristic_locus → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : residue_coordinate_space) • finite_coordinate_element W I₀))

structure ThetaResidueMeasureData (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (n : ℕ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset prime_measure_index) (G : Subgroup residue_coordinate_space) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → characteristic_locus → ℤ)
    (ε₁ δ' δ M η h_loc_230 ζ ρ : ℝ) where
  hw : pri_102
  hyps : PositiveScaleParameters t lam e S k i₀ n om
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)
  T : ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om (projective_residue_set N') ε₁ δ'
  prime_measure_eq_3 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  measure_upper_bound : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : theta_measure_condition OrthogonalMatrixSplitting n I₀ ![h_arg_9710, h_arg_7136] h_loc_230 (S + n + 2)
  lifts : ResidueBasisLifts W n h_arg_9710 h_arg_7136 I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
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

end com_125.Field.Quantitative_1.GeneralPosition_1

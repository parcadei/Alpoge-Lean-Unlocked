module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AffineRelationSystem_M23717
public import P.ExistsValuationComparisonFamily_M93186
public import P.CompatibleProjectiveFiltrations_M90152

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

def sum_sq_norm_inner_matrix_mul_vec_eq (ι : ℕ ↪ ℕ) (r : ℕ) : characteristic_locus → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0) ω

def field_range_le_of_ratios_generate (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : marked_geometric_fiber) : W.M.F :=
  optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale

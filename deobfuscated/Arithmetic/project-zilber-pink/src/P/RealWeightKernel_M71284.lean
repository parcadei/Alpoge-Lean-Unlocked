module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

def real_weight_2 (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def positive_part_div_scale (lam μ : ℝ) : ℝ := max μ 0 / lam

def real_weight_kernel (t lam μ : ℝ) : ℝ := 2 * real_weight_2 t μ - 1 - 2 * positive_part_div_scale lam μ

def integer_observable (H N' : ℕ) : characteristic_locus → ℤ := fun o => exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators H 0) o + (H : ℤ) * exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o

def integer_coordinate_1 (N' : ℕ) : characteristic_locus → ℤ := fun o => exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 2) o - exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators N' 1) o

def locus_weight_pair (H N' : ℕ) : Fin 2 → characteristic_locus → ℤ := ![integer_observable H N', integer_coordinate_1 N']

end com_125

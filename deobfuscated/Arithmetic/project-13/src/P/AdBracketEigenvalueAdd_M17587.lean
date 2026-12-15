import P.PolynomialAtlasHypotheses_M38138
import P.ValuationPowDegreeLeOfTotalDegreeLe_M16581

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem generator_depth_lt (hd : ∀ l, dep l ≤ n) (β : FilteredNilpotentGenerators dep) : FilteredNilpotentGenerators.mul_mem_of_compatible_extension β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end w_arith.G

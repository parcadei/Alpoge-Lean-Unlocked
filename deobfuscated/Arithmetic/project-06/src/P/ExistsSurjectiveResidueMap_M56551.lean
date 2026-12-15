module
public import P.RatFuncDerivation_M77348

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

def local_expansion_tail (P : PadicComplexValuation k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (local_expansion_tail P g n - algebraMap k F (P.ev (local_expansion_tail P g n))) / P.u

def padic_scalar_value (P : PadicComplexValuation k F) (g : F) : k :=
  let N : ℕ := (-P.valuation_pow_degree_le_of_total_degree_le g).toNat + 1
  P.ev (local_expansion_tail P (g * P.u ^ N) (N - 1))

variable (k) in
def exists_surjective_residue_map_1 (x : F) (P : PadicComplexValuation k F) (h : F) : k := padic_scalar_value P (h * rat_func_derivation k P.u x)

end IntermediateFieldArithmetic

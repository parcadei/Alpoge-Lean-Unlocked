import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.E.ValuationOperatorBounds

def mul_pair_indexed_matrix_apply (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def bounded_constant : ℕ := 6
def tot_100 : ℕ := 22
def isa_101 : ℕ := bounded_constant + 1 + 2 * tot_100
def dependent_of_analytic_membership : ℕ := isa_101 + 3
def level_bound (l : ℕ) : ℕ := mul_pair_indexed_matrix_apply bounded_constant l

end w_arith.E.ValuationOperatorBounds

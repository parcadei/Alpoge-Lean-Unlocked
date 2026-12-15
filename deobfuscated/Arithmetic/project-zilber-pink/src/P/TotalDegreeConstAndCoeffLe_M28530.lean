import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.E.ValuationOperatorBounds

def mul_pair_indexed_matrix_apply (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def pow_mul_pow_mem (N : ℕ) : ℕ := (N + 1) * N
def core_size_bound (S N : ℕ) : ℕ := pow_mul_pow_mem^[S] N
def bounded_constant : ℕ := 6
def tot_100 : ℕ := 22
def isa_101 : ℕ := bounded_constant + 1 + 2 * tot_100
def dependent_of_analytic_membership : ℕ := isa_101 + 3
def level_bound (l : ℕ) : ℕ := mul_pair_indexed_matrix_apply bounded_constant l
def auxiliary_scale (l : ℕ) : ℕ := core_size_bound (2 * level_bound l) (2 * (8 * (level_bound l + 1) ^ 2 * (l + (isa_101 + 2))))

theorem analytic_membership_constant_eq : dependent_of_analytic_membership = 54 := rfl

end w_arith.E.ValuationOperatorBounds

import P.Core_M81692

namespace NumberFieldEmbeddings_1

def core_dimension_bound (g : ℕ) : ℕ := (g + 1) * ((g + 1) * 2 ^ 2) ^ g

def core_dimension_bound_1 (_g N k : ℕ) : ℕ := N * k

end NumberFieldEmbeddings_1

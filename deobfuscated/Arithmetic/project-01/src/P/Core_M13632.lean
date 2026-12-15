import P.CoordinateFieldConditionMatrix_M57991
import P.FilteredSpaceSucc_M15893
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
theorem fin : complex_family_condition := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S h => h.den.elim fun e ⟨Δ, m, z, b⟩ => Pol_101.delta_mul_mem_power S h e Δ m z b
end ValuedFieldExtensions_3.DifferentialGeneratingSystem

import P.EquivariantCoordinateAlgebra_M95339

namespace int_106

open Height

def up {M : Equ_100} (p : Fin 6 → M × M) : Fin 6 → Alg_100 × Alg_100 := fun i => ((p i).1, (p i).2)

end int_106

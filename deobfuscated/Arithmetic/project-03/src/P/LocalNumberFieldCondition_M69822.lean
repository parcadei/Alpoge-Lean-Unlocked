import P.EquivariantCoordinateAlgebra_M95339

namespace int_106

def local_number_field_condition_4 : Prop :=
  ∀ (k : Equ_100) [NumberField k] (p : ℕ) [Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p) (z : Alg_100),
    (∀ g : compatible_group_actions k, padic_automorphism_condition e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end int_106

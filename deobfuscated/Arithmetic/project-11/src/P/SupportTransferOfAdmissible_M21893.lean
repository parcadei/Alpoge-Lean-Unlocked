module

public import P.WedgeDerivativePullbackSmul_M61814
import P.SupportTransferBound_M91622
import P.ExistsMultipleOfEigenvalueMem_M50888

@[expose] public section

namespace Ari_102.PolynomialEliminationData
variable [Val] {D i x x' w s : ℕ} {p : MonomialParameters}
theorem support_transfer_of_admissible (h : admissible_support_index D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    monomial_parameter_condition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (finite_window.nonempty_iterated_ideal_bounds h).elim fun S => finite_window.support_transfer_bound S hx hs
theorem support_bound_of_admissible (h : admissible_support_index D i p x w s) (hs : w ≤ s) : monomial_parameter_condition_2 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (finite_window.nonempty_iterated_ideal_bounds h).elim fun S => finite_window.uniform_support_bound_1 S hs

end Ari_102.PolynomialEliminationData

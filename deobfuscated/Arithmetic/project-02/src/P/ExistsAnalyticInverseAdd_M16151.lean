module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Pol_100
variable {G : ℕ → ℕ}

namespace EquivariantRadialContraction
variable (h : EquivariantRadialContraction G)
include h

theorem alg_size_arithmetic : Pol_100.integral_subfield_condition_1 G := h.1

theorem exists_bounded_rational_representation : Pol_100.is_adapted_family G := h.2.1

theorem dependent : Pol_100.pol_104 G := h.2.2.1

theorem derivation_complexity_bound : Pol_100.integral_extension_condition_1 G := h.2.2.2.2.2.2.2.1

theorem norm : Pol_100.rational_matrix_height_condition G := h.2.2.2.2.2.2.2.2.1

theorem quotient_jacobian_relation : Pol_100.IsIntegralPlanePresentation G := h.2.2.2.2.2.2.2.2.2.1

theorem finite_monomial_family_bound : Pol_100.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end EquivariantRadialContraction

namespace integral_subfield_condition_1
variable (h : Pol_100.integral_subfield_condition_1 G) {E : FinitelyIndexedField} {g : ℕ} {a : E.K}
include h

theorem exi_104 (ha : Alg_102 g E.y a) : Alg_102 (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem power_series_condition_map (ha : Alg_102 g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Alg_102 (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end integral_subfield_condition_1

end w_arith.V.EffectiveForm_1.Pol_100

import P.FieldRangeLeOfRatiosGenerate_M73263
set_option autoImplicit false

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial E291425

theorem IntegralFieldRealization.localized_indicator_weight_sub_eq {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → GeneratedDegreeBound κ 1} {q : GeneratedDegreeBound κ 2} (h : IntegralFieldRealization m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end AlgebraicCoordinates_1.admissible_local_sections

module
public import P.IntermediateFieldPolynomialCondition_M82164

@[expose] public section

noncomputable section

namespace w_arith.IntegralWeierstrassModels_2

open NumberField IsDedekindDomain

private theorem min_order_le_of_valuation_le {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (finite_place_order v x) (finite_place_order v y) ≤ finite_place_order v z := by
  have exh_100 : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold finite_place_order; exact neg_le_neg exh_100)

theorem height_one_prime_bound_3 : weierstrass_prime_condition := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact min_order_le_of_valuation_le v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact min_order_le_of_valuation_le v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro eva_108
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => eva_108 (by unfold finite_place_order; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have exh_100 := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold finite_place_order; exact (neg_lt_neg exh_100).le)]
      unfold finite_place_order
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have exh_100 := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold finite_place_order; exact (neg_lt_neg exh_100).le)]
      unfold finite_place_order
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end w_arith.IntegralWeierstrassModels_2

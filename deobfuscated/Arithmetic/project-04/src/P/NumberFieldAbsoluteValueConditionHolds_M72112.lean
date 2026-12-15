module
public import P.DedekindIntegralityCondition_M99136
public import P.SupremumPow_M81613

@[expose] public section

noncomputable section

namespace w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition

open NumberField

theorem number_field_absolute_value_condition_holds_6 : finite_place_log_sup_sum_base_change := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    w_arith.uniform_boundedness_of_preperiodic_points.has_unique_ideal_factorization.sum_finite_place_log_base_change (K := F) (L := L) x hx

end w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition

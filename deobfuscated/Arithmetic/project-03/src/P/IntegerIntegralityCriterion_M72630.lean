module

public import P.IntegralCoefficientCondition_M03648

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition

open w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33

public theorem integer_integrality_criterion : rat_adjoin_integrally_closed_criterion := by
  intro K _ _ ι μ w v _ wed_100 nonvanishing_on_closed_ball_of_frequently
  have h_loc_18930 : rat_adjoin_range v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (wed_100 k).1)
  have hAC : rat_adjoin_range v ≤ (integralClosure (rat_adjoin_range w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (wed_100 k).2)
  let toC : rat_adjoin_range v →+* integralClosure (rat_adjoin_range w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (rat_adjoin_range v) (gen w) := (Subalgebra.inclusion h_loc_18930).toAlgebra
  haveI : FaithfulSMul (rat_adjoin_range v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective h_loc_18930)
  haveI : IsIntegrallyClosedIn (rat_adjoin_range v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective h_loc_18930, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (rat_adjoin_range w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (rat_adjoin_range w) (x : K) :=
      isIntegral_trans (A := integralClosure (rat_adjoin_range w) K) _ hxC
    exact ⟨⟨x, nonvanishing_on_closed_ball_of_frequently x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (rat_adjoin_range v) (gen w)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition

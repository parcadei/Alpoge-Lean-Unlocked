import P.ExistsCurveWithoutFrobeniusLift_M16388
import P.NumberFieldConstant_M78892

namespace w_arith.ValuedFieldExtensions_5

open NumberField IsDedekindDomain

def dedekind_extension_condition_80 : Prop := ∃ (C : SmoothCurve_1 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.prime_matrix_condition_of_siegel_geometry ∧ filtration_data_of_injective_cast C l ≠ 0 ∧
  number_field_constant_2 C l ≤ 3 / 2 ∧ 3 ≤ submodule_dimension_bound_of_span C l

theorem invariant_family_cardinality_condition.local_exponent_sum_sub_correction (h : curve_local_constant_bound) : exists_curve_without_frobenius_lift → dedekind_extension_condition_80 := by
  rintro ⟨C, l, h3, h1, h0, -⟩
  have h4 : 1 ≤ filtration_data_of_injective_cast C l := le_iInf₂ fun ν hν => by
    exact_mod_cast Nat.pos_of_ne_zero fun e => h0 (e ▸ hν)
  refine ⟨C, l, h3, (zero_lt_one.trans_le h4).ne', ((h ℚ C l (by omega)).2.2 _ h1).trans ?_, ?_⟩
  · have : (3 : ℝ) ≤ C.prime_matrix_condition_of_siegel_geometry := by exact_mod_cast h3
    rw [weighted_product_le_of_bounds, if_pos (by linarith)]
    norm_num
  · refine ENat.toNat_le_toNat (m := 3) (le_min ?_ (le_mul_of_one_le_right' h4))
      ((min_le_left _ _).trans_lt (ENat.coe_lt_top _)).ne
    exact_mod_cast (by omega : 3 ≤ 2 * C.prime_matrix_condition_of_siegel_geometry - 2)

end w_arith.ValuedFieldExtensions_5

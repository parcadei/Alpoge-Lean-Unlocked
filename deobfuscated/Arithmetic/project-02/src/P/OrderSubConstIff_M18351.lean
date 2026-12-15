import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem local_bound_pow (hC : Bou_101) (x : Place_1 k F) {u : F} (h : x.finrank_le_sum_local_contributions 1 u) (n : ℕ) : x.finrank_le_sum_local_contributions n (u ^ n) := by
  induction n with
  | zero => simpa using x.constant_regular_at_place hC.field_algebra_condition 1
  | succ n ih => simpa [pow_succ] using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ih h

theorem not_regular_inv_iff_vanishing (hC : Bou_101) (x : Place_1 k F) {u : F} (hu : u ≠ 0) : ¬x.finrank_le_sum_local_contributions 0 u⁻¹ ↔ x.finrank_le_sum_local_contributions 1 u := by
  rw [x.filtration_iff_le_valuation (inv_ne_zero hu), x.filtration_iff_le_valuation hu, x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hu]
  omega

theorem regular_mul_pow (hC : Bou_101) {u a : F} (hu : u ≠ 0) (ha : ∀ x : Place_1 k F, x.finrank_le_sum_local_contributions 0 u⁻¹ → x.finrank_le_sum_local_contributions 0 a) :
    ∃ n : ℕ, ∀ x : Place_1 k F, x.finrank_le_sum_local_contributions 0 u → x.finrank_le_sum_local_contributions 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.algebraic_relation k F a a0).toFinset.sup fun x => (-x.valuation_pow_degree_le_of_total_degree_le a).toNat, fun x hx => ?_⟩
  by_cases h : x.finrank_le_sum_local_contributions 0 a
  · simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h (x.place_condition_pow hC hx _)
  · have h1 := Finset.le_sup (f := fun x : Place_1 k F => (-x.valuation_pow_degree_le_of_total_degree_le a).toNat)
      ((hC.algebraic_relation k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.place_order_antitone ?_ (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (Or.inr le_rfl)
      (local_bound_pow hC x ((not_regular_inv_iff_vanishing hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem order_sub_const_iff (hC : Bou_101) (x : Place_1 k F) (f : F) (l : k) :
    x.finrank_le_sum_local_contributions 1 (f - algebraMap k F l) ↔ x.finrank_le_sum_local_contributions 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.vanishing_order_sub_value hC h.1⟩
  have h2 : x.finrank_le_sum_local_contributions 0 f := by
    simpa using hC.to_add_valuation_1 _ _ x 0 _ _ (x.place_order_antitone (by norm_num) h1) (x.constant_regular_at_place hC.field_algebra_condition l)
  have h3 := (x.place_val_eq_zero_iff hC (x.place_order_antitone (by norm_num) h1)).2 h1
  rw [x.val_sub_1 hC h2 (x.constant_regular_at_place hC.field_algebra_condition l), x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem regular_sub_constant_iff (hC : Bou_101) (x : Place_1 k F) (f : F) (l : k) : x.finrank_le_sum_local_contributions 0 (f - algebraMap k F l) ↔ x.finrank_le_sum_local_contributions 0 f :=
  ⟨fun h => by simpa using hC.to_add_valuation_1 _ _ x 0 _ _ h (x.constant_regular_at_place hC.field_algebra_condition l),
    fun h => x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 h (x.constant_regular_at_place hC.field_algebra_condition l)⟩

theorem regular_pow_add_iff (hC : Bou_101) (x : Place_1 k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.finrank_le_sum_local_contributions 0 f → x.finrank_le_sum_local_contributions 0 g)
    (h2 : x.finrank_le_sum_local_contributions 0 f⁻¹ → x.finrank_le_sum_local_contributions 0 (g * f⁻¹ ^ n)) : x.finrank_le_sum_local_contributions 0 (f ^ (n + 1) + g) ↔ x.finrank_le_sum_local_contributions 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.to_add_valuation_1 _ _ x 0 _ _ (x.place_condition_pow hC h _) (h1 h)⟩
  have h3 : x.finrank_le_sum_local_contributions 0 f⁻¹ := x.place_order_antitone (by norm_num) ((not_regular_inv_iff_vanishing hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h (x.place_condition_pow hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

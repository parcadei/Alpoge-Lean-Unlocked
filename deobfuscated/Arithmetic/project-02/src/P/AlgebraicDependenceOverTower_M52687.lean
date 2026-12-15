import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498
import P.ExistsCoordinateAttainingLow_M76670
import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace Local_1

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [IsCurveFunctionField Ω F] {t : Ω}

def algebraic_dependence_over_tower (b : Valuation Ω ℝ≥0) (P : Place_1 Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.exists_bounded_homogeneous_reduction ^ P.valuation_pow_degree_le_of_total_degree_le g))

variable (hC : Bou_101) {b : Valuation Ω ℝ≥0} {P : Place_1 Ω F}
include hC

theorem tower_relation_ne_zero {g : F} (hg : g ≠ 0) : algebraic_dependence_over_tower b P g ≠ 0 := (map_ne_zero b).2 (normalized_element_order_zero_and_val_ne_zero hC P hg).2.2

theorem dependence_factor_mul {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : algebraic_dependence_over_tower b P (g * g') = algebraic_dependence_over_tower b P g * algebraic_dependence_over_tower b P g' := by
  unfold algebraic_dependence_over_tower
  rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F P g g' hg hg', zpow_add₀ (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), mul_div_mul_comm,
    P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr (normalized_element_order_zero_and_val_ne_zero hC P hg).2.1.ge)
      (Or.inr (normalized_element_order_zero_and_val_ne_zero hC P hg').2.1.ge), map_mul]

theorem nonsingular_bounded_ratio_multiplier_coordinates (hm : ValuationActionHypotheses L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : Place_1 Ω F) :
    Isn_100 fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s P b.1) := by
  obtain ⟨i, hi, h⟩ := exists_coordinate_attaining_low hs P
  simp only [exists_column_choice_for_det_product, sup_eq_sup_filter_ne_zero _ fun i => P.val (s i / P.exists_bounded_homogeneous_reduction ^ low s P)]
  exact local_sup_extension_bound hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (normalized_element_order_zero_and_val_ne_zero hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.finrank_le_sum_local_contributions 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le g) a ∧ b (P.val (a / P.exists_bounded_homogeneous_reduction ^ P.valuation_pow_degree_le_of_total_degree_le g)) ≤ algebraic_dependence_over_tower b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h1
    (Or.inr (normalized_element_order_zero_and_val_ne_zero hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.valuation_pow_degree_le_of_total_degree_le g = P.valuation_pow_degree_le_of_total_degree_le g' ∧ algebraic_dependence_over_tower b P g = algebraic_dependence_over_tower b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨evr_100, blm_100⟩ := le hC hV hg h.ge
  have e : P.valuation_pow_degree_le_of_total_degree_le g = P.valuation_pow_degree_le_of_total_degree_le g' := le_antisymm ((P.filtration_iff_le_valuation hg').1 evr_100) ((P.filtration_iff_le_valuation hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at blm_100)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : polynomial_family_relation S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = hom_100 (is_algebraic_of_mem_adjoin_1 K S) V ∧
    P.valuation_pow_degree_le_of_total_degree_le g = -exists_monic_division_degree_bound Ω S P ∧ algebraic_dependence_over_tower b P g = exists_column_choice_for_det_product (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := exists_valuation_maximizer (K := K) hS V
  have h0 : g ≠ 0 := fun h => vanishing_bound_ne_zero (is_algebraic_of_mem_adjoin_1 K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ matrix_lift_vanishing_bound hS V s.2)
  have h2 : P.valuation_pow_degree_le_of_total_degree_le g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := exists_coordinate_attaining_low hS.eval_ne_zero_iff_eventually P
    exact le_antisymm (h ▸ (P.filtration_iff_le_valuation hi).1 (h1 i).1) (low_le_order (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [exists_monic_division_degree_bound, derivation_matrix_eq_neg_low hC hS.eval_ne_zero_iff_eventually, neg_neg, h2], ?_⟩
  rw [exists_column_choice_for_det_product, ← h2, algebraic_dependence_over_tower]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.exists_bounded_homogeneous_reduction ^ P.valuation_pow_degree_le_of_total_degree_le g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end Local_1

theorem logarithmic_sum_bound_1 : logarithmic_sum_bound := by
  intro ⟨hC, hA⟩ h_arg_7840 _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := h_arg_7840 L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : is_metric_interpolant K, matrix_abs_value L Ω F N → ∃ S T : Finset F, polynomial_family_relation S ∧ polynomial_family_relation T ∧ SamePowerClasses L Ω N (is_algebraic_of_mem_adjoin_1 K S - is_algebraic_of_mem_adjoin_1 K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, matrix_abs_value L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = hom_100 N (V P b) ∧
      P.valuation_pow_degree_le_of_total_degree_le g = -(exists_monic_division_degree_bound Ω (S N) - exists_monic_division_degree_bound Ω (T N)) P ∧ Local_1.algebraic_dependence_over_tower b.1 P g =
        exists_column_choice_for_det_product (fun s : S N => (s : F)) P b.1 / exists_column_choice_for_det_product (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := Local_1.top hC (v2 P b) (hS N h)
    obtain ⟨g', exi_122, evr_100, blm_100, def_100⟩ := Local_1.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 exi_122, by rw [hN N h _ (v1 P b).over, vanishing_bound_sub, map_div₀, map_div₀, a1, evr_100], ?_, ?_⟩
    · rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 a0 exi_122, a2, blm_100, Finsupp.sub_apply]
      ring
    · rw [← a3, ← def_100, eq_div_iff (Local_1.tower_relation_ne_zero hC exi_122), ← Local_1.dependence_factor_mul hC (div_ne_zero a0 exi_122) exi_122, div_mul_cancel₀ _ exi_122]
  refine ⟨fun N => exists_monic_division_degree_bound Ω (S N) - exists_monic_division_degree_bound Ω (T N),
    fun N P b => exists_column_choice_for_det_product (fun s : S N => (s : F)) P b.1 / exists_column_choice_for_det_product (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', exi_122, evr_100, blm_100, def_100⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ex N'' ((h.add h').congr e) P b
    have := Local_1.eq hC (v2 P b) c0 (mul_ne_zero a0 exi_122) (by
      rw [c1, e _ (v1 P b).over, vanishing_bound_add, map_mul, map_mul, a1, evr_100])
    rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F P _ _ a0 exi_122, Local_1.dependence_factor_mul hC a0 exi_122, a2, a3, blm_100, def_100, c2, curve_point_vanishing_of_fiber_hypotheses, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := Local_1.top hC (v2 P b) hR
    obtain ⟨g', exi_122, evr_100, blm_100, def_100⟩ := ex _ (absval_matrix_of_finite_lift hR) P b
    have := Local_1.eq hC (v2 P b) exi_122 a0 (evr_100.trans a1.symm)
    rw [a2, a3, blm_100, def_100, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.normalized_element_order_zero_and_val_ne_zero hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (Local_1.nonsingular_bounded_ratio_multiplier_coordinates hC hm (hS N h).eval_ne_zero_iff_eventually P) (Local_1.nonsingular_bounded_ratio_multiplier_coordinates hC hm (hT N h).eval_ne_zero_iff_eventually P)
    refine (congrArg Isn_100 (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, val_131 (Inter.det_product_choice_ne_zero hC (hS N h).eval_ne_zero_iff_eventually P _)
      (inv_ne_zero (Inter.det_product_choice_ne_zero hC (hT N h).eval_ne_zero_iff_eventually P _)), val_102, sub_eq_add_neg]
  · rw [dot_singleton_coordinate, ParameterIdentities.right hB (hN N h).polynomial_expression_bound_map_of_monomials, map_sub, mul_sub, CartierDivisor.total_degree_aeval_le_of_affine_1, Int.cast_sub]
    exact congrArg₂ _ (hB.has_100 F y hy _ _ (hS N h).eval_ne_zero_iff_eventually).fibre (hB.has_100 F y hy _ _ (hT N h).eval_ne_zero_iff_eventually).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.algebraic_extension_condition_1 Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := Local_1.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

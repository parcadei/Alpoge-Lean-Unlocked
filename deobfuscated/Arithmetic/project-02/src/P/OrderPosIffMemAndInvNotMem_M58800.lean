import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section DifferentialCoordinateSystem

variable {k E : Type} [Field k] [Field E] [Algebra k E] [IsCurveFunctionField k E]

private theorem exists_unique_simple_pole {α : Type} (D : α →₀ ℤ)
    (h : (D.sum fun _ n => max 0 (-n)) = 1) :
    ∃ P, max 0 (-D P) = 1 ∧ ∀ Q, Q ≠ P → max 0 (-D Q) = 0 := by
  unfold Finsupp.sum at h
  have hnn : ∀ x, 0 ≤ max 0 (-D x) := fun x => le_max_left _ _
  obtain ⟨P, hP, hP0⟩ : ∃ P ∈ D.support, max 0 (-D P) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hle : max 0 (-D P) ≤ 1 := h ▸ Finset.single_le_sum (fun x _ => hnn x) hP
  refine ⟨P, le_antisymm hle (by have := hnn P; omega), fun Q hQ => ?_⟩
  by_cases hQs : Q ∈ D.support
  · have hsub : ({Q, P} : Finset α) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair hQ, h] at h2
    have := hnn Q
    have := hnn P
    omega
  · rw [Finsupp.notMem_support_iff.1 hQs]
    simp

private theorem exists_uniformizer_with_unique_zero (hC : Bou_101) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : Place_1 k E, P.valuation_pow_degree_le_of_total_degree_le t = 1 ∧ ∀ Q : Place_1 k E, 0 < Q.valuation_pow_degree_le_of_total_degree_le t → Q = P := by
  have exc_101 : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, exists_weighted_homogeneous_monic_relation⟩ := hC.divisor_degree_1 k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at exists_weighted_homogeneous_monic_relation
  obtain ⟨P, hP, hQ⟩ := exists_unique_simple_pole _ exists_weighted_homogeneous_monic_relation
  have com_102 : ∀ Q : Place_1 k E, IntermediateFieldIndependence_2.hol_100 k t⁻¹ Q = -Q.valuation_pow_degree_le_of_total_degree_le t := fun Q => by
    rw [w_arith.IntermediateFieldIndependence_2.holomorphic_order_eq_valuation_exponent hC.algebraic_relation (inv_ne_zero exc_101), Q.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 exc_101]
  refine ⟨P, ?_, fun Q h_ne_zero_368 => ?_⟩
  · rw [com_102, neg_neg] at hP
    omega
  · by_contra eva_108
    have := hQ Q eva_108
    rw [com_102, neg_neg] at this
    omega

private theorem order_pos_iff_mem_and_inv_not_mem (hC : Bou_101) (P : Place_1 k E) {y : E} (hy : y ≠ 0) :
    0 < P.valuation_pow_degree_le_of_total_degree_le y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.field_algebra_condition_4 k E P, hC.field_algebra_condition_4 k E P, P.filtration_iff_le_valuation hy, P.filtration_iff_le_valuation (inv_ne_zero hy),
    P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hy]
  omega

omit [IsCurveFunctionField k E] in
private theorem aeval_mem_place_ring (P : Place_1 k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.coefficient_map_eq a) (pow_mem hg n)

private theorem order_aeval_eq_root_multiplicity (hC : Bou_101) (P : Place_1 k E) {g : E} {c : k}
    (hg : P.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have h_cont_114 : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, Place_1.valuation_eq_exp_neg_order] at hg
    exact zero_ne_one hg
  have exi_115 : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have h_loc_23712 : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.field_algebra_condition_4 k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.coefficient_map_eq c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have h_loc_9456 : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [h_loc_9456, h, mul_zero]
  have h_loc_1968 : P.valuation_pow_degree_le_of_total_degree_le (aeval g s) = 0 := by
    have hy : P.finrank_le_sum_local_contributions 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (Or.inr hg.ge : P.finrank_le_sum_local_contributions 1 (g - algebraMap k E c))
        ((hC.field_algebra_condition_4 k E P _).1 (aeval_mem_place_ring P h_loc_23712 u))
      simpa using this
    have h0 : P.finrank_le_sum_local_contributions 0 (aeval g s) := by
      rw [hsplit]
      exact hC.to_add_valuation_1 k E P 0 _ _ (P.constant_regular_at_place hC.field_algebra_condition _) (P.place_order_antitone (by norm_num) hy)
    rw [P.filtration_iff_le_valuation hs0] at h0
    by_contra eva_108
    have h1 : P.finrank_le_sum_local_contributions 1 (aeval g s) := (P.filtration_iff_le_valuation hs0).2 (by omega)
    have h2 := P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact exi_115 (P.constant_eq_zero_of_vanishing hC.field_algebra_condition h2)
  rw [h_loc_9456, hC.intermediate_field_polynomial_condition_holds_6 k E P _ _ (pow_ne_zero _ h_cont_114) hs0, P.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 h_cont_114, hg, h_loc_1968]
  ring

private theorem has_value_iff_sub_order_pos (hC : Bou_101) {f : E} (c : k) (x : Place_1 k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c) ↔ 0 < x.valuation_pow_degree_le_of_total_degree_le (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.sub_residue_mem_next hC.field_extension_condition_31 h0
    rw [x.filtration_iff_le_valuation hfc] at this
    omega
  · intro h
    have h1 : x.finrank_le_sum_local_contributions 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h1⟩
    have := hC.to_add_valuation_1 k E x 0 _ _ (x.place_order_antitone (by norm_num) h1) (x.constant_regular_at_place hC.field_algebra_condition c)
    simpa using this

omit [IsCurveFunctionField k E] in
private theorem adjoin_simple_gen_eq_top_1 (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have wed_100 : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, wed_100] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end DifferentialCoordinateSystem

theorem place_interpolation_property : valued_field_base_change_condition := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have trace_bound_of_entry_bounds : Transcendental k f := transcendental_of_ne_constants hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.integer_intermediate_condition k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with h_arg_10410
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have is_unit_of_matrix_base_change : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have h_loc_9456 : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    trace_bound_of_entry_bounds ⟨r, hr, by rw [← is_unit_of_matrix_base_change, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with h_arg_2983
  have lie_103 : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero lie_103 (h_loc_9456 q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with h_arg_6956
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [h_arg_6956, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have exc_101 : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have h_loc_3363 : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← adjoin_simple_gen_eq_top_1 f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, h_arg_6956, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, h_loc_14659⟩ := exists_uniformizer_with_unique_zero hC h_loc_3363 hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 exc_101
  have h_exists_120 : ∀ x : Place_1 k F, (x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c) ↔ x.rank_preserving_evaluation_bound k⟮f⟯ = P := by
    intro x
    rw [has_value_iff_sub_order_pos hC c x hfc, order_pos_iff_mem_and_inv_not_mem hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.rank_preserving_evaluation_bound k⟮f⟯).valuation_pow_degree_le_of_total_degree_le t ↔ x.rank_preserving_evaluation_bound k⟮f⟯ = P :=
      ⟨h_loc_14659 _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, order_pos_iff_mem_and_inv_not_mem hC _ exc_101]
    exact Iff.rfl
  obtain ⟨S, hS, h_le_7064⟩ := hC.valuation_norm_eq_sum k k⟮f⟯ F P a ha
  have hsum :=
    finsum_eq_sum_filter (fun x : Place_1 k F => x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c) (fun x => x.valuation_pow_degree_le_of_total_degree_le a) S
      (fun x hx _ => (hS x).1 ((h_exists_120 x).1 hx))
  have h_loc_2669 : ∑ x ∈ S with (x.finrank_le_sum_local_contributions 0 f ∧ x.val f = c), x.valuation_pow_degree_le_of_total_degree_le a = ∑ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le a :=
    Finset.sum_filter_of_ne fun x hx _ => (h_exists_120 x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.valuation_pow_degree_le_of_total_degree_le a).trans ?_
  · convert h_loc_2669 using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← h_le_7064, ← h_arg_2983]
  have h_loc_11712 : P.valuation_pow_degree_le_of_total_degree_le (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.intermediate_field_polynomial_condition_holds_6 k k⟮f⟯ P N (aeval g q) lie_103 (h_loc_9456 q hq)
  rw [hK, order_aeval_eq_root_multiplicity hC P h_loc_11712 (h_loc_9456 p hp), order_aeval_eq_root_multiplicity hC P h_loc_11712 (h_loc_9456 q hq)] at h1
  omega

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

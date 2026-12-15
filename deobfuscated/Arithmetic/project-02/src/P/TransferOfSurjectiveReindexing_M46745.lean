import P.EquivariantRadialContraction_M86133
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.ValuationTopology

open IntermediateFieldIndependence_2 Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def filter_valuation_subring (hΦ : EventuallyFieldHom (U : Filter I) Φ) (Q : ∀ i, Place_1 k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.exists_bounded_local_ideal_expansion] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.exi_106 a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.exi_104 a] with i g1 g2 lift_compatibility_of_intertwining
      rw [lift_compatibility_of_intertwining] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem independent_triple_or_tends_to_order (hL : TwoPointTestFunction U φ Φ) (Q : ∀ i, Place_1 k (F i)) :
    IndependentTriple U Φ Q ∨ ∃ P : Place_1 k₀ F₀, tends_to_order U Φ Q P := by
  by_cases h : filter_valuation_subring U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ filter_valuation_subring U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨filter_valuation_subring U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).coefficient_map_eq _

end Limit

theorem val_eq_zero_of_not_regular (L : Bou_101) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]
    (P : Place_1 k K) {a : K} (ha : ¬P.finrank_le_sum_local_contributions 0 a) : P.val a = 0 := by
  unfold Place_1.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.to_add_valuation_1 k K P 0 _ _ (P.place_order_antitone (by norm_num) hc) (P.constant_regular_at_place L.field_algebra_condition c)
  · rfl

section tends_to_order

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
  [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : Bou_101) (hL : TwoPointTestFunction U φ Φ)
  {Q : ∀ i, Place_1 k (F i)} {P : Place_1 k₀ F₀} (hT : tends_to_order U Φ Q P)
include L hL hT

theorem combined_theta_relation_vanishes {u : F₀} (hu : P.valuation_pow_degree_le_of_total_degree_le u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.field_algebra_condition_4 k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.field_algebra_condition_4 k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.valuation_exponent_inv_3 L.intermediate_field_polynomial_condition_holds_6 hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.exi_104 u, hL.hom.local_factor_congruence hu0] with i g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial
  rw [lift_compatibility_of_intertwining] at g2
  have e1 := ((Q i).filtration_iff_le_valuation level_subgroup_of_matrix_and_polynomial).mp ((L.field_algebra_condition_4 k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).filtration_iff_le_valuation (inv_ne_zero level_subgroup_of_matrix_and_polynomial)).mp ((L.field_algebra_condition_4 k (F i) (Q i) _).mp g2)
  rw [(Q i).valuation_exponent_inv_3 L.intermediate_field_polynomial_condition_holds_6 level_subgroup_of_matrix_and_polynomial] at e2
  omega

theorem eventually_positive_uniformizer_order : ∀ᶠ i in U, 0 < (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) := by
  have hz := P.rec_101 L.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero L.algebraic_extension_condition_3
  have h1 : P.exists_bounded_homogeneous_reduction ∈ P.R := (L.field_algebra_condition_4 k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.exists_bounded_homogeneous_reduction⁻¹ ∉ P.R := by
    rw [L.field_algebra_condition_4 k₀ F₀ P, P.filtration_iff_le_valuation (inv_ne_zero h_loc_8439), P.valuation_exponent_inv_3 L.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.exists_bounded_homogeneous_reduction⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.exi_104 P.exists_bounded_homogeneous_reduction, hL.hom.local_factor_congruence h_loc_8439] with i g1 g2 lift_compatibility_of_intertwining
  rw [g2, L.field_algebra_condition_4 k (F i) (Q i), (Q i).filtration_iff_le_valuation (inv_ne_zero lift_compatibility_of_intertwining), (Q i).valuation_exponent_inv_3 L.intermediate_field_polynomial_condition_holds_6 lift_compatibility_of_intertwining] at g1
  omega

theorem valuation_exponent_eq_of_agree (f : F₀) : ∀ᶠ i in U, (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i f) = P.valuation_pow_degree_le_of_total_degree_le f * (Q i).valuation_pow_degree_le_of_total_degree_le (Φ i P.exists_bounded_homogeneous_reduction) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.exists_bounded_local_ideal_expansion] with i hi
    rw [hf, hi, (Q i).valuation_eq_exp_neg_order, P.valuation_eq_exp_neg_order, zero_mul]
  set z := P.exists_bounded_homogeneous_reduction
  have hz := P.rec_101 L.algebraic_extension_condition_3
  have h_loc_8439 : z ≠ 0 := P.homogeneous_reduction_ne_zero L.algebraic_extension_condition_3
  set n := P.valuation_pow_degree_le_of_total_degree_le f
  have hme_111 : z ^ (-n) ≠ 0 := zpow_ne_zero _ h_loc_8439
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf hme_111
  have hu : P.valuation_pow_degree_le_of_total_degree_le (f * z ^ (-n)) = 0 := by
    rw [L.intermediate_field_polynomial_condition_holds_6 k₀ F₀ P _ _ hf hme_111, P.valuation_exponent_zpow_1 L.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ h_loc_8439, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [combined_theta_relation_vanishes U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.adjoin_zpow_and_map z n,
    hL.hom.local_factor_congruence hu0, hL.hom.local_factor_congruence h_loc_8439] with i g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
  rw [hfu, g2, lift_compatibility_of_intertwining, L.intermediate_field_polynomial_condition_holds_6 k (F i) (Q i) _ _ level_subgroup_of_matrix_and_polynomial (zpow_ne_zero _ polynomial_bound_of_joint_filtration), g1,
    (Q i).valuation_exponent_zpow_1 L.intermediate_field_polynomial_condition_holds_6 polynomial_bound_of_joint_filtration, zero_add]

theorem transfer_of_surjective_reindexing (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.finrank_le_sum_local_contributions 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.finrank_le_sum_local_contributions 1 g := P.sub_residue_mem_next L.field_extension_condition_31 hf
    filter_upwards [valuation_exponent_eq_of_agree U L hL hT g, eventually_positive_uniformizer_order U L hL hT, hL.hom.fg_adjoin_and_is_transcendence_basis f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.valuation_bound_zero_iff g] with i g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
    apply (Q i).transfer_of_surjective_reindexing L.intermediate_field_polynomial_condition_holds_6 L.to_add_valuation_1 L.field_algebra_condition L.field_extension_condition_31
    rw [← level_subgroup_of_matrix_and_polynomial, ← lift_compatibility_of_intertwining]
    rcases hg with hg | hg
    · exact Or.inl (polynomial_bound_of_joint_filtration.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.field_algebra_condition_4 k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.exists_bounded_local_ideal_expansion] with i g1 g2
    rw [val_eq_zero_of_not_regular L P hf, g2]
    exact val_eq_zero_of_not_regular L (Q i) fun h => g1 ((L.field_algebra_condition_4 k (F i) (Q i) _).mpr h)

end tends_to_order

end ValuationTopology

open ValuationTopology in
theorem intermediate_polynomial_filter_condition : polynomial_adjoin_condition_3 := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨independent_triple_or_tends_to_order U hL Q, fun P hT f => ?_⟩
  filter_upwards [eventually_positive_uniformizer_order U L hL hT, valuation_exponent_eq_of_agree U L hL hT f, transfer_of_surjective_reindexing U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

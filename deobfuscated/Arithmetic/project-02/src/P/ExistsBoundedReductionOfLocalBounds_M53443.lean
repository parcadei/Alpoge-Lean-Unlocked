import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_extension_condition_holds

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : Bou_101)
include hC

theorem order_mul_uniformizer_pow {E : CartierDivisor Ω F} {a : F} (ha0 : a ≠ 0) (P : Place_1 Ω F) :
    P.valuation_pow_degree_le_of_total_degree_le (a * P.exists_bounded_homogeneous_reduction ^ E P) = P.valuation_pow_degree_le_of_total_degree_le a + E P := by
  rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F P _ _ ha0 (zpow_ne_zero _ (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3)),
    P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), P.rec_101 hC.algebraic_extension_condition_3, mul_one]

theorem nonneg_of_invariant_approximation {E : CartierDivisor Ω F} {a : F} (ha : a ∈ galois_double_theta_translate Ω E) (ha0 : a ≠ 0) (P : Place_1 Ω F) :
    0 ≤ P.valuation_pow_degree_le_of_total_degree_le a + E P := by
  have h := place_reduction_bound hC ha P
  rwa [P.filtration_iff_le_valuation (mul_ne_zero ha0 (zpow_ne_zero _ (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3))),
    order_mul_uniformizer_pow hC ha0] at h

theorem reduction_zero_iff_order {E : CartierDivisor Ω F} {a : F} (ha : a ∈ galois_double_theta_translate Ω E) (ha0 : a ≠ 0) (P : Place_1 Ω F) :
    P.val (a * P.exists_bounded_homogeneous_reduction ^ E P) = 0 ↔ P.valuation_pow_degree_le_of_total_degree_le a + E P ≠ 0 := by
  have hy : a * P.exists_bounded_homogeneous_reduction ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3))
  have h0 := nonneg_of_invariant_approximation hC ha ha0 P
  constructor
  · intro h
    have h1 := P.sub_residue_mem_next hC.field_extension_condition_31 (place_reduction_bound hC ha P)
    rw [h, map_zero, sub_zero, P.filtration_iff_le_valuation hy, order_mul_uniformizer_pow hC ha0] at h1
    omega
  · intro h
    apply P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
    rw [map_zero, sub_zero, P.filtration_iff_le_valuation hy, order_mul_uniformizer_pow hC ha0]
    omega

theorem place_val_zero (P : Place_1 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (0 : Ω)

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : Place_1 Ω F)
    (hf : ∀ i ∈ s, P.finrank_le_sum_local_contributions 0 (f i)) :
    P.finrank_le_sum_local_contributions 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.local_contribution_bound_zero 0, by simpa using place_val_zero hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, wed_100⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h_loc_7991 := hf j (Finset.mem_insert_self j s)
    have hm : P.finrank_le_sum_local_contributions 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hC.field_algebra_condition (c j)) h_loc_7991
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.to_add_valuation_1 Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hm hg, wed_100,
      P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (P.constant_regular_at_place hC.field_algebra_condition (c j)) h_loc_7991,
      P.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]

theorem mem_divisor_support_iff_value_zero {E : CartierDivisor Ω F} {a : F} (ha : a ∈ galois_double_theta_translate Ω E) (ha0 : a ≠ 0) (P : Place_1 Ω F) :
    P ∈ (hol_100 Ω a + E).support ↔ P.val (a * P.exists_bounded_homogeneous_reduction ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation ha0,
    reduction_zero_iff_order hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

variable (Ω) in
def exists_simultaneous_valuation_witness (S : Finset F) (l : S → L) : F := ∑ i : S, algebraic_relation_of_cofinite_specializations Ω (l i) * (i : F)

def exi_110 (S : Finset F) (P : Place_1 Ω F) (i : S) : Ω := P.val ((i : F) * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P)

omit [IsCurveFunctionField Ω F] in
theorem convex_combination_mem_unit_interval {S : Finset F} (hS : ∀ s ∈ S, s ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S)) (l : S → L) :
    exists_simultaneous_valuation_witness Ω S l ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem regular_linear_combination (hC : Bou_101) {S : Finset F} (hS : ∀ s ∈ S, s ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S)) (l : S → L)
    (P : Place_1 Ω F) :
    P.val (exists_simultaneous_valuation_witness Ω S l * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) = ∑ i, algebraMap L Ω (l i) * exi_110 S P i := by
  simp only [exists_simultaneous_valuation_witness, Finset.sum_mul, mul_assoc]
  exact (place_val_linear_combination hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) P fun i _ => place_reduction_bound hC (hS i i.2) P).2

omit [IsCurveFunctionField Ω F] in
theorem sign_product_identity {S : Finset F} (P : Place_1 Ω F) (h : exists_monic_division_degree_bound Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    exists_column_choice_for_det_product (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (exi_110 S P i) := by
  simp only [exists_column_choice_for_det_product, exi_110, h, zpow_neg, div_eq_mul_inv]

end

end valuation_extension_condition_holds

theorem valuation_extension_condition_holds : valuation_field_hypothesis_1 := by
  intro hB hAv h_loc_16413 L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS exists_weighted_homogeneous_monic_relation Q hQ
  have hC := hB.1
  obtain ⟨h_loc_3728, -, h_loc_4062⟩ := h_loc_16413 Ω F
  obtain ⟨hmem, -, h_loc_17015⟩ := h_loc_3728 S hS
  obtain ⟨hA1, hA2, complex_derivative_eq⟩ := hAv L Ω t hL S
  have := hL.is_alg_closed_1
  have weierstrass_root_parameters : ∀ P : Place_1 Ω F, valuation_extension_condition_holds.exi_110 S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, h_loc_11950⟩ := h_loc_17015 P
    exact (valuation_extension_condition_holds.reduction_zero_iff_order hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, h_loc_8439, h_loc_8973⟩ := hA2 F (fun i : S => (i : F)) hS.eval_ne_zero_iff_eventually
  obtain ⟨analytic_at_of_local_condition, hlo_200⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => h_loc_8439 h.symm, hQ⟩)
  have hs0 : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition ≠ 0 := by
    have := h_loc_8973 analytic_at_of_local_condition (hlo_200 z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have h_loc_14289 := valuation_extension_condition_holds.convex_combination_mem_unit_interval hmem analytic_at_of_local_condition
  have h_diff := valuation_extension_condition_holds.mem_divisor_support_iff_value_zero hC h_loc_14289 hs0
  obtain ⟨BinaryPolynomial_1, hP2⟩ : (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition) + exists_monic_division_degree_bound Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg CartierDivisor.finrank_adjoin_le_card_of_galois_labels h
    have h0 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (0 : CartierDivisor Ω F) = 0 := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    rw [CartierDivisor.support_partial_degree_add, hC.algebra_condition_12 Ω F _ hs0, h0] at h1
    omega
  have := hC.algebraic_field_condition_1 Ω F
  obtain ⟨scaled_corrections_mem_valuation_subring, hP1⟩ := Infinite.exists_notMem_finset (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition) + exists_monic_division_degree_bound Ω S).support
  have h_ne_zero_672 : ∑ i, algebraMap L Ω (analytic_at_of_local_condition i) * valuation_extension_condition_holds.exi_110 S scaled_corrections_mem_valuation_subring i ≠ 0 := by
    rw [← valuation_extension_condition_holds.regular_linear_combination hC hmem analytic_at_of_local_condition scaled_corrections_mem_valuation_subring]
    exact fun h => hP1 ((h_diff scaled_corrections_mem_valuation_subring).mpr h)
  obtain ⟨-, has_maximal_galois_displacement, h_le_5239, h_loc_3705⟩ := complex_derivative_eq (valuation_extension_condition_holds.exi_110 S scaled_corrections_mem_valuation_subring) analytic_at_of_local_condition h_ne_zero_672
  have hz : ∀ P : Place_1 Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • valuation_extension_condition_holds.exi_110 S P i ≠ 0 := fun P => hA2 Ω (valuation_extension_condition_holds.exi_110 S P) (weierstrass_root_parameters P)
  choose valuation_subring_coordinate_criterion h_arg_11351 hzf using hz
  obtain ⟨l1, level_ne_one⟩ := hA1 (has_maximal_galois_displacement ∪ (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition) + exists_monic_division_degree_bound Ω S).support.image valuation_subring_coordinate_criterion) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨h_le_5239, fun ⟨P, _, h⟩ => h_arg_11351 P h⟩)
  have hV1 : ∀ P ∈ (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition) + exists_monic_division_degree_bound Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * valuation_extension_condition_holds.exi_110 S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (level_ne_one _ (Finset.mem_union_right _ (Finset.mem_image_of_mem valuation_subring_coordinate_criterion hP)))
    simpa only [smul_eq_mul] using this
  have h_loc_13363 := hV1 BinaryPolynomial_1 hP2
  have hp2 := (complex_derivative_eq (valuation_extension_condition_holds.exi_110 S BinaryPolynomial_1) l1 h_loc_13363).1
  have integral_finset := h_loc_3705 l1 (fun z hz => level_ne_one z (Finset.mem_union_left _ hz)) _ hp2
  have h_loc_444 := valuation_extension_condition_holds.convex_combination_mem_unit_interval hmem l1
  have hs1 : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 ≠ 0 := fun h => h_loc_13363 (by
    rw [← valuation_extension_condition_holds.regular_linear_combination hC hmem l1 BinaryPolynomial_1, h, zero_mul, valuation_extension_condition_holds.place_val_zero hC])
  have h_loc_6271 : four_term_relation Ω [-valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition / valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1] := by
    intro v wed_100 e he
    rw [List.mem_singleton] at wed_100
    subst wed_100
    have h1 : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition = algebraMap Ω F (-e) * valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (h_diff BinaryPolynomial_1).mp hP2
    rw [h1, mul_assoc, BinaryPolynomial_1.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
      (BinaryPolynomial_1.constant_regular_at_place hC.field_algebra_condition _) (place_reduction_bound hC h_loc_444 BinaryPolynomial_1),
      BinaryPolynomial_1.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, valuation_extension_condition_holds.regular_linear_combination hC hmem l1 BinaryPolynomial_1] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact h_loc_13363 h3
  have h_loc_16502 := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (h_loc_4062 _ h_loc_6271).1
  have hfin := ((integral_finset.union h_loc_16502).union
    (Q.image fun z => -(analytic_at_of_local_condition ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨h_arg_11251, h_arg_8887⟩, h_loc_16318⟩, hc0⟩ := hc
  have hsplit : ∀ P : Place_1 Ω F,
      P.val (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i) * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) =
        P.val (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) +
          algebraMap L Ω c * P.val (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) := by
    intro P
    simp only [valuation_extension_condition_holds.regular_linear_combination hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i) =
      valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition + algebraMap Ω F (algebraMap L Ω c) * valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 := by
    simp only [valuation_extension_condition_holds.exists_simultaneous_valuation_witness, algebraic_relation_of_cofinite_specializations, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit BinaryPolynomial_1
    rw [h, zero_mul, valuation_extension_condition_holds.place_val_zero hC, (h_diff BinaryPolynomial_1).mp hP2, zero_add,
      valuation_extension_condition_holds.regular_linear_combination hC hmem l1 BinaryPolynomial_1] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) h_loc_13363 h1.symm
  have ham := valuation_extension_condition_holds.convex_combination_mem_unit_interval hmem (fun i => analytic_at_of_local_condition i + c * l1 i)
  refine ⟨fun i => analytic_at_of_local_condition i + c * l1 i, valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i),
    (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i)) + exists_monic_division_degree_bound Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have h_loc_7661 : (fun i => analytic_at_of_local_condition i + c * l1 i) ⬝ᵥ z = analytic_at_of_local_condition ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [h_loc_7661] at h
    have h0 := hlo_200 z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply h_loc_16318
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have co_mul_vec_eq_map_of_real_mul_vec : (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i)) + exists_monic_division_degree_bound Ω S) P =
        P.valuation_pow_degree_le_of_total_degree_le (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i)) + exists_monic_division_degree_bound Ω S P := by
      rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation ha0]
    have hn := valuation_extension_condition_holds.nonneg_of_invariant_approximation hC ham ha0 P
    have hle : P.valuation_pow_degree_le_of_total_degree_le (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i)) + exists_monic_division_degree_bound Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) = 0
      · have hP : P ∉ (hol_100 Ω (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition) + exists_monic_division_degree_bound Ω S).support := fun hP =>
          hV1 P hP (by rw [← valuation_extension_condition_holds.regular_linear_combination hC hmem l1 P]; exact h1)
        have h0 : P.val (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P) ≠ 0 := fun h =>
          hP ((h_diff P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (valuation_extension_condition_holds.reduction_zero_iff_order hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have h_loc_21188 : P.valuation_pow_degree_le_of_total_degree_le (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1) + exists_monic_division_degree_bound Ω S P = 0 := by
          by_contra h
          exact h1 ((valuation_extension_condition_holds.reduction_zero_iff_order hC h_loc_444 hs1 P).mpr h)
        have hdc : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 * (valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition / valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1) =
            valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition := mul_div_cancel₀ _ hs1
        have hu : valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S (fun i => analytic_at_of_local_condition i + c * l1 i) = -valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 *
            (-valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition / valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have eva_108 : -valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition / valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.intermediate_field_polynomial_condition_holds_6 Ω F P _ _ (neg_ne_zero.mpr hs1) eva_108
        rw [← hu, P.valuation_neg hC.intermediate_field_polynomial_condition_holds_6] at h4
        apply h_arg_8887
        show ∃ P : Place_1 Ω F, 2 ≤ P.valuation_pow_degree_le_of_total_degree_le (-valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S analytic_at_of_local_condition / valuation_extension_condition_holds.exists_simultaneous_valuation_witness Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [co_mul_vec_eq_map_of_real_mul_vec]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * valuation_extension_condition_holds.exi_110 S BinaryPolynomial_1 i) =
        Finset.univ.sup fun i => b.1 (valuation_extension_condition_holds.exi_110 S BinaryPolynomial_1 i)
    · refine ⟨BinaryPolynomial_1, ?_⟩
      rw [hsplit, (h_diff BinaryPolynomial_1).mp hP2, zero_add, valuation_extension_condition_holds.regular_linear_combination hC hmem l1 BinaryPolynomial_1, map_mul, b.2.1 c hc0,
        one_mul, hb, valuation_extension_condition_holds.sign_product_identity BinaryPolynomial_1 (h_loc_17015 BinaryPolynomial_1).1]
    · refine ⟨scaled_corrections_mem_valuation_subring, ?_⟩
      rw [valuation_extension_condition_holds.regular_linear_combination hC hmem _ scaled_corrections_mem_valuation_subring, valuation_extension_condition_holds.sign_product_identity scaled_corrections_mem_valuation_subring (h_loc_17015 scaled_corrections_mem_valuation_subring).1]
      by_contra h
      exact h_arg_11251 ⟨b, hb, h⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

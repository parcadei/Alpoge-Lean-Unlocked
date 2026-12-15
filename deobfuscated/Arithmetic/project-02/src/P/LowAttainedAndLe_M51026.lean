import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

omit [IsCurveFunctionField Ω F] in
theorem low_attained_and_le {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : Place_1 Ω F) :
    (∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.valuation_pow_degree_le_of_total_degree_le (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = n}.Finite :=
    (Set.finite_range fun i => P.valuation_pow_degree_le_of_total_degree_le (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have eva_108 : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem eva_108 hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem order_eq_neg_low (hC : Bou_101) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : Place_1 Ω F) : exists_linear_derivation_matrix Ω s P = -low s P := by
  unfold exists_linear_derivation_matrix
  apply CartierDivisor.divisor_of_function_apply
  have hsub : (Function.support fun P : Place_1 Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : Place_1 Ω F | P.valuation_pow_degree_le_of_total_degree_le (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := low_attained_and_le s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.algebraic_relation Ω F _ i.2).subset hsub

omit [IsCurveFunctionField Ω F] in
theorem degree_nonneg_of_effective_1 {D : CartierDivisor Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels :=
  Finsupp.sum_nonneg fun P _ => h P

omit [IsCurveFunctionField Ω F] in
theorem degree_pos_of_effective_of_pos {D : CartierDivisor Ω F} (h : ∀ P, 0 ≤ D P) {P : Place_1 Ω F} (hP : 0 < D P) :
    0 < D.finrank_adjoin_le_card_of_galois_labels := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.finrank_adjoin_le_card_of_galois_labels = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem exists_element_attaining_valuation_exponent (hC : Bou_101) (S : Finset F) (hS : polynomial_family_relation S) :
    (∀ s ∈ S, s ∈ galois_double_theta_translate Ω (exists_monic_division_degree_bound Ω S)) ∧ 0 ≤ (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels ∧ ∀ P : Place_1 Ω F,
      exists_monic_division_degree_bound Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s = -exists_monic_division_degree_bound Ω S P := by
  obtain ⟨s0, hs0, h_ne_zero_1215⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, h_ne_zero_1215⟩
  have h_loc_17015 : ∀ P, exists_monic_division_degree_bound Ω S P = -low (fun s : S => (s : F)) P := fun P => order_eq_neg_low hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨h_loc_17015 P, ?_⟩⟩
  · rw [hC.algebraic_extension_condition_1 Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [h_loc_17015, neg_neg]
      exact (low_attained_and_le _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (exists_monic_division_degree_bound Ω S + hol_100 Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, h_loc_17015, holomorphic_order_eq_valuation_exponent hC.algebraic_relation h_ne_zero_1215]
      have := (low_attained_and_le _ hex P).2 ⟨s0, hs0⟩ h_ne_zero_1215
      simp only at this
      omega
    have := degree_nonneg_of_effective_1 hle
    rwa [CartierDivisor.support_partial_degree_add, hC.algebra_condition_12 Ω F s0 h_ne_zero_1215, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (low_attained_and_le _ hex P).1
    exact ⟨i, i.2, hi, by rw [h_loc_17015, neg_neg]; exact e⟩

theorem mem_translate_sub_principal_iff (hC : Bou_101) (a : F) (E : CartierDivisor Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ galois_double_theta_translate Ω (E - hol_100 Ω a) ↔ φ ∈ galois_double_theta_translate Ω E := by
  rw [hC.algebraic_extension_condition_1 Ω F, hC.algebraic_extension_condition_1 Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation ha]
  by_cases hφ : φ = 0
  · simp [hφ, Place_1.finrank_le_sum_local_contributions]
  rw [P.filtration_iff_le_valuation (mul_ne_zero ha hφ), P.filtration_iff_le_valuation hφ, hC.intermediate_field_polynomial_condition_holds_6 Ω F P a φ ha hφ]
  omega

theorem degree_bound_of_pair (hC : Bou_101) (u : F) (hu : four_term_relation Ω [u]) :
    0 < (exists_monic_division_degree_bound Ω ({1, u} : Finset F)).finrank_adjoin_le_card_of_galois_labels := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : Place_1 Ω F, ¬P.finrank_le_sum_local_contributions 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.field_algebra_condition_20 Ω F u h
    exact hnc c hc
  rw [P.filtration_iff_le_valuation hu0] at hP
  have hm := (exists_element_attaining_valuation_exponent (Ω := Ω) hC ({1, u} : Finset F) (pair_one_admissible u)).1
  have h1 : ∀ Q : Place_1 Ω F, 0 ≤ exists_monic_division_degree_bound Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.algebraic_extension_condition_1 Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.filtration_iff_le_valuation one_ne_zero, Q.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6] at this
    omega
  have h2 := (hC.algebraic_extension_condition_1 Ω F _ u).mp (hm u (by simp)) P
  rw [P.filtration_iff_le_valuation hu0] at h2
  exact degree_pos_of_effective_of_pos h1 (P := P) (by omega)

theorem finite_ramified_values (hC : Bou_101) (u : F) (hu : four_term_relation Ω [u]) :
    {c : Ω | ∃ P : Place_1 Ω F, 2 ≤ P.valuation_pow_degree_le_of_total_degree_le (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.continuous_polynomial_eq Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have eva_108 : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.finrank_le_sum_local_contributions 1 (u - algebraMap Ω F c) := (P.filtration_iff_le_valuation eva_108).mpr (by omega)
  refine ⟨P, ?_, P.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hg⟩
  have hz := P.rec_101 hC.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  obtain ⟨hDz, hK⟩ := Φ.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  set z := P.exists_bounded_homogeneous_reduction with h_arg_1171
  have h_loc_11105 : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.valuation_pow_degree_le_of_total_degree_le (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ h_loc_8439]
  have log_height_linear_family : h ≠ 0 := div_ne_zero eva_108 h_loc_8439
  have h_loc_2362 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le h := by
    rw [hh, P.ord_div hC.intermediate_field_polynomial_condition_holds_6 eva_108 h_loc_8439, hz]
    omega
  have h_loc_4606 : h ∈ P.R := (hC.field_algebra_condition_4 Ω F P h).mpr ((P.filtration_iff_le_valuation log_height_linear_family).mpr (by omega))
  have key := (hC.field_finset_condition Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ h_loc_11105]; exact P.R.one_mem) h h_loc_4606
  have h_loc_16679 : P.finrank_le_sum_local_contributions 0 (a h) := (hC.field_algebra_condition_4 Ω F P _).mp key
  have h_le_4758 : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have h_loc_22054 : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ h_loc_11105, smul_eq_mul, smul_eq_mul]
  have has_independent_restrictions : P.finrank_le_sum_local_contributions 1 ((D z)⁻¹) := by
    rw [← h_le_4758, h_loc_22054]
    refine hC.to_add_valuation_1 Ω F P 1 _ _ ?_ ?_
    · simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 ((P.filtration_iff_le_valuation h_loc_8439).mpr hz.ge) h_loc_16679
    · rw [mul_one]
      exact (P.filtration_iff_le_valuation log_height_linear_family).mpr h_loc_2362
  rw [P.filtration_iff_le_valuation (inv_ne_zero h_loc_11105), P.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h_loc_11105] at has_independent_restrictions
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem polynomial_field_property_2 : comparison_condition := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => exists_element_attaining_valuation_exponent hB.1 S hS, fun a E ha φ => mem_translate_sub_principal_iff hB.1 a E ha φ,
    fun u hu => ⟨finite_ramified_values hB.1 u hu, degree_bound_of_pair hB.1 u hu⟩⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

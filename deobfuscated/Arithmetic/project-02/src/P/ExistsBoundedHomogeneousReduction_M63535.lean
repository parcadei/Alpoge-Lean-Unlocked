import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FunctionFieldSpan

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem coefficient_le_degree_of_effective (D : CartierDivisor L K) (h : ∀ Q, 0 ≤ D Q) (P : Place_1 L K) : D P ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  classical
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem automorphism_eq_one_of_fixes_generator (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem hilbert_function_bounds (hC : Bou_101) (h_arg_4449 : AdmissibleSubobjectAction) (X : Frame L K) (P Q : Place_1 L K) (x : K)
    (hxP : P.valuation_pow_degree_le_of_total_degree_le x = 1) (hxQ : Q.valuation_pow_degree_le_of_total_degree_le x = -1) (hxR : ∀ R : Place_1 L K, R ≠ P → R ≠ Q → R.valuation_pow_degree_le_of_total_degree_le x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (arithmeticAction_1 φ P = P → arithmeticAction_1 φ Q = Q → eventually_exists_algebraic_model φ P * eventually_exists_algebraic_model φ Q = 1) ∧ (arithmeticAction_1 φ P = Q → arithmeticAction_1 φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := h_arg_4449 L K X
  have hbij := (hA φ φ).2.2.2.1
  have trace_bound_of_entry_bounds := (hA φ φ).2.2.2.2.1
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_eq_exp_neg_order] at hxP
    exact absurd hxP (by norm_num)
  have h_ne_zero_1065 : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have h_loc_11950 : ∀ R : Place_1 L K, R.valuation_pow_degree_le_of_total_degree_le (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(arithmeticAction_1 φ R').ord_div hM h_ne_zero_1065 hx0, (trace_bound_of_entry_bounds R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : arithmeticAction_1 φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : arithmeticAction_1 φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.field_algebra_condition_20 L K _ (fun R => Or.inr (h_loc_11950 R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero h_ne_zero_1065 hx0 hc
    have coordinate_pair_polynomial_1 := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have h_loc_18550 := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.constant_mem_and_eval hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, hxP, zpow_one] at coordinate_pair_polynomial_1
    rw [hc, Q.constant_mem_and_eval hM hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31, hxQ, zpow_neg_one] at h_loc_18550
    have h_ne_zero_839 : eventually_exists_algebraic_model φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at h_loc_18550
      exact hc0 h_loc_18550
    rw [← coordinate_pair_polynomial_1, h_loc_18550, inv_mul_cancel₀ h_ne_zero_839]
  · intro hP hQ
    have h_loc_11950 : ∀ R : Place_1 L K, R.valuation_pow_degree_le_of_total_degree_le (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ h_ne_zero_1065 hx0, (trace_bound_of_entry_bounds R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : arithmeticAction_1 φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : arithmeticAction_1 φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.field_algebra_condition_20 L K _ (fun R => Or.inr (h_loc_11950 R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero h_ne_zero_1065 hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact automorphism_eq_one_of_fixes_generator (φ ^ 2) x hgen h2

theorem exists_bounded_homogeneous_reduction (hC : Bou_101) (X : Frame L K) (P Q : Place_1 L K) (x : K)
    (hxP : P.valuation_pow_degree_le_of_total_degree_le x = 1) (hxQ : Q.valuation_pow_degree_le_of_total_degree_le x = -1) (hxR : ∀ R : Place_1 L K, R ≠ P → R ≠ Q → R.valuation_pow_degree_le_of_total_degree_le x = 0)
    (R : Place_1 L K) (h_arg_8706 : R ≠ P) (matrix_submodule_condition_23 : R ≠ Q) : X.K R = -R.valuation_pow_degree_le_of_total_degree_le (X.D x) := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_eq_exp_neg_order] at hxP
    exact absurd hxP (by norm_num)
  have h_loc_15761 : ∀ R' : Place_1 L K, R' ≠ Q → R'.finrank_le_sum_local_contributions 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have mem_base_of_mem_dvr_localizations : R.finrank_le_sum_local_contributions 1 t := by rw [ht]; exact R.sub_residue_mem_next hC.field_extension_condition_31 (h_loc_15761 R matrix_submodule_condition_23)
  have exc_101 : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.field_algebra_condition L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have h_loc_6494 : ∀ R' : Place_1 L K, R' ≠ Q → R'.finrank_le_sum_local_contributions 0 t := fun R' h => by
    rw [ht]; exact R'.local_bound_sub hM hC.to_add_valuation_1 (h_loc_15761 R' h) (R'.constant_regular_at_place hC.field_algebra_condition _)
  have h_loc_8926 : Q.finrank_le_sum_local_contributions (-1) t := by
    rw [ht]
    exact Q.local_bound_sub hM hC.to_add_valuation_1 (Or.inr (le_of_eq hxQ.symm)) (Q.place_order_antitone (by norm_num) (Q.constant_regular_at_place hC.field_algebra_condition _))
  have hD0 : ∀ R', 0 ≤ (hol_100 L t + Finsupp.single Q 1 : CartierDivisor L K) R' := by
    intro R'
    rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation exc_101, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.filtration_iff_le_valuation exc_101).1 h_loc_8926
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.filtration_iff_le_valuation exc_101).1 (h_loc_6494 R' h)
      omega
  have hs1 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single Q (1 : ℤ) : CartierDivisor L K) = 1 := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have hle := coefficient_le_degree_of_effective _ hD0 R
  rw [CartierDivisor.support_partial_degree_add, hC.algebra_condition_12 L K t exc_101, zero_add, hs1, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation exc_101,
    Finsupp.single_apply, if_neg (Ne.symm matrix_submodule_condition_23)] at hle
  have hto : R.valuation_pow_degree_le_of_total_degree_le t = 1 := by
    have := (R.filtration_iff_le_valuation exc_101).1 mem_base_of_mem_dvr_localizations
    omega
  have h_loc_9617 : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.field_extension_condition_11 L K X R t hto, h_loc_9617]

theorem dual_tangent_relation (hC : Bou_101) (X : Frame L K) (P Q : Place_1 L K) (hg : prime_matrix_condition_of_siegel_geometry L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.valuation_pow_degree_le_of_total_degree_le x = 1) (hxQ : Q.valuation_pow_degree_le_of_total_degree_le x = -1) (hxR : ∀ R : Place_1 L K, R ≠ P → R ≠ Q → R.valuation_pow_degree_le_of_total_degree_le x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2) = 1 ∧
      Q.val (y * (Q.exists_bounded_homogeneous_reduction / X.D Q.exists_bounded_homogeneous_reduction) ^ 2) = 1 := by
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hI := hC.algebraic_extension_condition_1
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.valuation_eq_exp_neg_order] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨hne_103, hKP⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hxP
  have hxi : Q.valuation_pow_degree_le_of_total_degree_le x⁻¹ = 1 := by rw [Q.valuation_exponent_inv_3 hM hx0, hxQ]; norm_num
  obtain ⟨h_arg_497, h_arg_2325⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have h_le_4909 : X.K Q = -(Q.valuation_pow_degree_le_of_total_degree_le (X.D x)) - 2 := by
    have := congrArg Q.valuation_pow_degree_le_of_total_degree_le hlb
    rw [hM L K Q _ _ h_arg_497 hx0, Q.valuation_neg hM, hM L K Q _ _ (inv_ne_zero hx0) hne_103, Q.valuation_exponent_inv_3 hM hx0, hxQ] at this
    rw [h_arg_2325]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hne_103 hx0)
  have hyo : ∀ R : Place_1 L K, R.valuation_pow_degree_le_of_total_degree_le ((X.D x / x) ^ 2) = 2 * (R.valuation_pow_degree_le_of_total_degree_le (X.D x) - R.valuation_pow_degree_le_of_total_degree_le x) := by
    intro R
    rw [R.valuation_exponent_pow hM (div_ne_zero hne_103 hx0), R.ord_div hM hne_103 hx0]
    push_cast
    ring
  have h_mem_1144 : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ galois_double_theta_translate L _
    rw [hI]
    intro R
    rw [R.filtration_iff_le_valuation hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, h_le_4909]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, exists_bounded_homogeneous_reduction hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : Place_1 L K, CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single R (2 : ℤ) : CartierDivisor L K) = 2 :=
    fun R => by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).finrank_adjoin_le_card_of_galois_labels = 0 := by
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 L K X, hs, hs, hg]
    norm_num
  have hdim := hC.field_algebra_condition_13 L K _ (le_of_eq exists_weighted_homogeneous_monic_relation.symm)
  rw [exists_weighted_homogeneous_monic_relation] at hdim
  have h_le_52 : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.field_algebra_condition_18 L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 h_mem_1144)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.rec_101 hC.algebraic_extension_condition_3
    have h_loc_8439 := P.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
    obtain ⟨hDz, h_loc_21352⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
    have h_loc_21614 := hC.polynomial_algebra_condition_2 L K X P x hx0
    rw [hxP, Int.cast_one] at h_loc_21614
    have has_independent_restrictions : P.finrank_le_sum_local_contributions (-(X.K P) - 1) (X.D x / x) := by
      rw [P.filtration_iff_le_valuation (div_ne_zero hne_103 hx0), P.ord_div hM hne_103 hx0, hxP, hKP]
      omega
    have h_loc_11674 := hC.algebra_condition_2 L K X P P.exists_bounded_homogeneous_reduction _ hz has_independent_restrictions
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← h_loc_11674, h_loc_21614]
    have height_one_of_maximal_1 : P.valuation_pow_degree_le_of_total_degree_le s = 0 := by
      rw [hs, P.ord_div hM (mul_ne_zero (div_ne_zero hne_103 hx0) h_loc_8439) hDz,
        hM L K P _ _ (div_ne_zero hne_103 hx0) h_loc_8439, P.ord_div hM hne_103 hx0, hxP, hz]
      linarith [hKP, h_loc_21352]
    have local_valuation_transfer_of_variable_family : (X.D x / x) ^ 2 * (P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [local_valuation_transfer_of_variable_family, P.valuation_bound_of_curve_expansion hC (Or.inr height_one_of_maximal_1.ge), hvs, one_pow]
  · have hz := Q.rec_101 hC.algebraic_extension_condition_3
    have h_loc_8439 := Q.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
    obtain ⟨hDz, h_loc_21352⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 Q hz
    have h_loc_21614 := hC.polynomial_algebra_condition_2 L K X Q x hx0
    rw [hxQ] at h_loc_21614
    have has_independent_restrictions : Q.finrank_le_sum_local_contributions (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.filtration_iff_le_valuation (div_ne_zero hne_103 hx0), Q.ord_div hM hne_103 hx0, hxQ, h_le_4909]
      omega
    have h_loc_11674 := hC.algebra_condition_2 L K X Q Q.exists_bounded_homogeneous_reduction _ hz has_independent_restrictions
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.exists_bounded_homogeneous_reduction / X.D Q.exists_bounded_homogeneous_reduction := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← h_loc_11674, h_loc_21614]
      push_cast
      ring
    have height_one_of_maximal_1 : Q.valuation_pow_degree_le_of_total_degree_le s = 0 := by
      rw [hs, Q.ord_div hM (mul_ne_zero (div_ne_zero hne_103 hx0) h_loc_8439) hDz,
        hM L K Q _ _ (div_ne_zero hne_103 hx0) h_loc_8439, Q.ord_div hM hne_103 hx0, hxQ, hz]
      linarith [h_le_4909, h_loc_21352]
    have local_valuation_transfer_of_variable_family : (X.D x / x) ^ 2 * (Q.exists_bounded_homogeneous_reduction / X.D Q.exists_bounded_homogeneous_reduction) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [local_valuation_transfer_of_variable_family, Q.valuation_bound_of_curve_expansion hC (Or.inr height_one_of_maximal_1.ge), hvs]
    norm_num

end FunctionFieldSpan

theorem intermediate_field_span_bound : scheme_setting_of_growth_and_differentials := by
  intro hC h_arg_4449 L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.exists_genus_zero_generator L K P Q hg hPQ
  exact ⟨fun φ => FunctionFieldSpan.hilbert_function_bounds hC h_arg_4449 X P Q x hxP hxQ hxR hgen φ,
    FunctionFieldSpan.dual_tangent_relation hC X P Q hg hPQ x hxP hxQ hxR⟩

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence

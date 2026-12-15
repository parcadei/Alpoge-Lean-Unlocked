import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_frame_of_matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem divisor_of_family_eq {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (φ : Place_1 k K → ℤ)
    (D : CartierDivisor k K) (h : ∀ P, φ P = D P) : CartierDivisor.witt_vector_of_family φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [CartierDivisor.divisor_of_function_apply _ hfin]

theorem map_prod_zpow_eq_sum (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have ten_101 : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have h_loc_4489 : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, ten_101 a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), ten_101 a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      h_loc_4489 _ hj0, ih hs]

variable {S : FiniteFieldFamily L}

def factorial_mem_prime_of_log_norm_bound (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) (x : Place_1 Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def exists_affine_pullback_unit_bound (M : AnalyticLocalSection Ω F S) (E : CartierDivisor Ω F) (β : S.monodromy_comparison_condition) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), factorial_mem_prime_of_log_norm_bound M β x ^ (-E x)

variable [IsCurveFunctionField Ω F] {t : Ω} {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S}

theorem hilbert_function_bounds (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (hM : LocalSectionSlopeCondition b.1 M) :
    CompatibleLocalFactors M (M.gen X)⁻¹ ∧ height_ratio_le M (M.gen X)⁻¹ = X.K ∧
      ∀ i, valuation_exponent M (M.gen X)⁻¹ i = S.d i ∧ coordinate_value_sup M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.has_100
  have hG := k.loc.exists_finite_bihomogeneous_relations L Ω F t hB X b S M hM
  have hO := k.loc.finite_valuation_condition_8 L Ω F t hB X b S M hM
  have h_mem_2526 := k.loc.skel L S
  have hK := k.normal_level_of_local_section hB hM
  have hV := hM.toCompatibleValuationReductions
  have h_lt_573 : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have eva_108 : ∀ i, Nonempty (Place_1 L (S.K i)) := fun i => by
    have := hC.algebraic_field_condition_1 L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold AnalyticLocalSection.complex_differentiable_iff_antilinear_zero at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have h_loc_2787 : ∀ β : S.monodromy_comparison_condition, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have h_mem_1227 : CompatibleLocalFactors M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (h_loc_2787 ⟨i, P⟩).trans (h_loc_2787 ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.filtration_data_of_injective_cast
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.algebra_map_mem_of_valuation_le_one hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.not_mem_iff_fixed.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.algebra_map_mem_of_valuation_le_one hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (hg0 _), (hG (M.sp x)).1 x (M.over_specialization x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨h_mem_1227, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold height_ratio_le
    refine divisor_of_family_eq _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (hg0 _), (hG (M.sp x)).1 x (M.over_specialization x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (h_lt_573 i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero hc.le).mp hc
    have e : coordinate_divisor M (M.gen X)⁻¹ i =
        (S.X i).K + S.component_divisor i - hol_100 L (M.red i (c • X.D (M.z i))) := by
      unfold coordinate_divisor
      refine divisor_of_family_eq _ _ fun P => ?_
      have h1 := hK.translate_arithmetic_action (⟨i, P⟩ : S.monodromy_comparison_condition) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.even_height_inequalities_zero _ 1 one_ne_zero] at h1
      have h2 := hK.translate_arithmetic_action (⟨i, P⟩ : S.monodromy_comparison_condition) _ _ (hg0 ⟨i, P⟩) (h_lt_573 i)
      have h3 := hK.eq_dehomogenization_of_homogeneous_iff (⟨i, P⟩ : S.monodromy_comparison_condition) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.eq_dehomogenization_of_homogeneous_iff (⟨i, P⟩ : S.monodromy_comparison_condition) _ c hc
      have hrf : M.cusp_norm_bounds X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold AnalyticLocalSection.cusp_norm_bounds
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.valuation_eq_one_iff_red_ne_zero (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := h_mem_2526.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.ord_div hC.intermediate_field_polynomial_condition_holds_6 hn1 hsk.1] at h5
      have h_loc_23083 : P.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, P⟩) = (S.X i).K P + S.component_divisor i P := hsk.2
      change M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.valuation_pow_degree_le_of_total_degree_le (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (X.D (M.z i)) = P.valuation_pow_degree_le_of_total_degree_le (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        holomorphic_order_eq_valuation_exponent hC.algebraic_relation hr0]
      omega
    unfold valuation_exponent FiniteFieldFamily.d
    rw [e, CartierDivisor.total_degree_aeval_le_of_affine_1, hC.algebra_condition_12 L (S.K i) _ hr0, sub_zero]
  · have := eva_108 i
    have e : (fun P : Place_1 L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => h_loc_2787 ⟨i, P⟩
    unfold coordinate_value_sup
    rw [e]
    exact ciSup_const

theorem dual_tangent_relation (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (hM : LocalSectionSlopeCondition b.1 M) (E : CartierDivisor Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast) : ∃ G, CompatibleLocalFactors M G ∧ height_ratio_le M G = E ∧
      coordinate_divisor M G = M.push E ∧ (∀ i, coordinate_value_sup M G i = 1) ∧ ∀ β ∈ S.filtration_data_of_injective_cast, G β = 1 := by
  have hC := k.has_100
  have hK := k.normal_level_of_local_section hB hM
  have hV := hM.toCompatibleValuationReductions
  have co_mul_vec_eq_map_of_real_mul_vec := k.loc.coord L Ω F t hB X b S M hM
  have eva_108 : ∀ i, Nonempty (Place_1 L (S.K i)) := fun i => by
    have := hC.algebraic_field_condition_1 L (S.K i)
    infer_instance
  have h_lt_40 : ∀ β x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (factorial_mem_prime_of_log_norm_bound M β x) = 1 := fun β x hx => ((co_mul_vec_eq_map_of_real_mul_vec β).1 x hx).2
  have eq_zero_of_rat_mul_integral : ∀ β x, M.Over x β → factorial_mem_prime_of_log_norm_bound M β x ≠ 0 := fun β x hx h => by
    have := h_lt_40 β x hx
    rw [h, Place_1.valuation_eq_exp_neg_order] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (factorial_mem_prime_of_log_norm_bound M β x) = 1 := fun β x hx => by
    unfold factorial_mem_prime_of_log_norm_bound
    rw [Valuation.map_sub_eq_of_lt_left, (co_mul_vec_eq_map_of_real_mul_vec β).2.2.1]
    rw [hV.ext, (co_mul_vec_eq_map_of_real_mul_vec β).2.2.1]
    exact ((co_mul_vec_eq_map_of_real_mul_vec β).1 x hx).1.1
  have h_loc_15611 : ∀ β x, M.Over x β → M.height_estimate_of_quartic_duplication Ω β (factorial_mem_prime_of_log_norm_bound M β x) = 1 := fun β x hx => by
    rw [hK.eq_dehomogenization_of_homogeneous_iff β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (co_mul_vec_eq_map_of_real_mul_vec β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((co_mul_vec_eq_map_of_real_mul_vec β).1 x hx).1.1
    unfold factorial_mem_prime_of_log_norm_bound
    rw [hV.red_sub hp.le hc.le, (hV.ad_mul_vec_eq_zero_map _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have h_ne_98 : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.valuation_pow_degree_le_of_total_degree_le (factorial_mem_prime_of_log_norm_bound M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((co_mul_vec_eq_map_of_real_mul_vec β).2.1 _ ((co_mul_vec_eq_map_of_real_mul_vec β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have h_loc_11991 : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : factorial_mem_prime_of_log_norm_bound M β x = factorial_mem_prime_of_log_norm_bound M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold factorial_mem_prime_of_log_norm_bound
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr h_loc_11991
    have hc0 := hC.field_algebra_condition Ω F y _ h_loc_11991
    rw [e, y.valuation_add_ge_min hC (eq_zero_of_rat_mul_integral β y hy) hc (by rw [h_lt_40 β y hy, hc0]; norm_num),
      h_lt_40 β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have analytic_polynomial_condition_of_special_linear : ∀ β, exists_affine_pullback_unit_bound M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (eq_zero_of_rat_mul_integral β x (hmem β x hx))
  have hbv : ∀ β : S.monodromy_comparison_condition, M.v β.1 (exists_affine_pullback_unit_bound M E β) = 1 := fun β => by
    unfold exists_affine_pullback_unit_bound
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have h_mem_54 : ∀ β ∈ S.filtration_data_of_injective_cast, exists_affine_pullback_unit_bound M E β = 1 := fun β hβ => by
    unfold exists_affine_pullback_unit_bound
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have h_loc_6967 : ∀ β, exists_affine_pullback_unit_bound M E (S.adj_100 β) = exists_affine_pullback_unit_bound M E β := fun β => by
    by_cases hn : β ∈ S.filtration_data_of_injective_cast
    · rw [h_mem_54 β hn, h_mem_54 _ (S.adjoint_mem_iff.mpr hn)]
    · rw [S.not_mem_iff_fixed.mp hn]
  have h_le_4266 : ∀ y : Place_1 Ω F, y.valuation_pow_degree_le_of_total_degree_le (exists_affine_pullback_unit_bound M E (M.sp y)) = -E y := fun y => by
    unfold exists_affine_pullback_unit_bound
    rw [map_prod_zpow_eq_sum y.valuation_pow_degree_le_of_total_degree_le (fun a a' ha ha' => hC.intermediate_field_polynomial_condition_holds_6 Ω F y a a' ha ha') (y.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6)
      _ _ _ fun x hx => eq_zero_of_rat_mul_integral _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [h_lt_40 _ y (M.over_specialization y), mul_one]
    · intro x hx hxy
      rw [h_ne_98 _ x y (hmem _ x hx) (M.over_specialization y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have h_loc_15772 : ∀ β : S.monodromy_comparison_condition, M.height_estimate_of_quartic_duplication Ω β (exists_affine_pullback_unit_bound M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.height_estimate_of_quartic_duplication Ω β 1 = 0 := by simpa using hK.even_height_inequalities_zero β 1 one_ne_zero
    unfold exists_affine_pullback_unit_bound
    rw [map_prod_zpow_eq_sum (M.height_estimate_of_quartic_duplication Ω β) (hK.translate_arithmetic_action β) h1 _ _ _ fun x hx => eq_zero_of_rat_mul_integral _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [h_loc_15611 β x (hmem β x hx), mul_one]
  refine ⟨exists_affine_pullback_unit_bound M E, ⟨analytic_polynomial_condition_of_special_linear, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, h_mem_54⟩
  · rw [h_loc_6967, div_self (analytic_polynomial_condition_of_special_linear β)]
    have := M.algebra_map_mem_of_valuation_le_one hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [h_le_4266, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold height_ratio_le
    exact divisor_of_family_eq _ _ fun x => by rw [h_le_4266, neg_neg]
  · funext i
    unfold coordinate_divisor AnalyticLocalSection.push
    congr 1
    funext P
    rw [h_loc_15772, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := eva_108 i
    unfold coordinate_value_sup
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (exists_affine_pullback_unit_bound M E ⟨i, P⟩) = 1)).trans ciSup_const

end valuation_frame_of_matrix

theorem valuation_frame_of_matrix : residue_field_extension_condition := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨valuation_frame_of_matrix.hilbert_function_bounds k hB X hM, fun E hE => valuation_frame_of_matrix.dual_tangent_relation k hB X hM E hE⟩

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound

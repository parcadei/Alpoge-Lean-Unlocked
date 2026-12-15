import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.FieldPointFunctor

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

theorem local_bound_of_over (hK : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L}
    {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.monodromy_comparison_condition} {x : Place_1 Ω F}
    (hx : M.Over x β) : x.finrank_le_sum_local_contributions 0 (q * M.gen X β ^ 2) := by
  by_cases tan_101 : q = 0
  · subst tan_101
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.valuation_independence_1 L Ω F t hB X b S M hM β 2 q).2.2.1 tan_101 x hx
  have hL := (hK.has_100.algebraic_extension_condition_1 Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 tan_101
  · simp at h1
    omega

theorem degree_sum_points {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (s : Finset (Place_1 k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : CartierDivisor k K).finrank_adjoin_le_card_of_galois_labels = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, CartierDivisor.support_partial_degree_add, ih, Finset.card_insert_of_notMem hP]
    simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index]
    ring

theorem finite_places_bound (hK : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t)
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} (hM : IntegralProjectiveFamily X b.1 M) (T : ∀ i, Finset (Place_1 L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.monodromy_comparison_condition) ∉ S.filtration_data_of_injective_cast) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.monodromy_comparison_condition → Place_1 Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    frame_valuation X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.has_100
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have uniform_point_valuation_bound := (hK.form.frame_valuation L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, uniform_point_valuation_bound] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.complex_differentiable_iff_antilinear_zero X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have h_loc_18471 : M.complex_differentiable_iff_antilinear_zero X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [h_loc_18471, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with h_arg_969
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.complex_differentiable_iff_antilinear_zero X 2 j q' = (b.1 c)⁻¹ * M.complex_differentiable_iff_antilinear_zero X 2 j q := by
    intro j
    simp only [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, h_arg_969, smul_div_assoc]
    rw [hM.toCompatibleValuationReductions.valuation_smul, map_inv₀]
  have hle : ∀ j, M.complex_differentiable_iff_antilinear_zero X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X 2 i q) (Finset.mem_univ j)
    rw [hi, h_loc_18471] at hj
    calc (b.1 c)⁻¹ * M.complex_differentiable_iff_antilinear_zero X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have bounded_field_representation_one : M.complex_differentiable_iff_antilinear_zero X 2 i q' = 1 := by rw [hvf, h_loc_18471, inv_mul_cancel₀ hbc]
  have h_loc_2874 := ((hK.form.filtered_piece_le_homogeneous_image L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.cusp_norm_bounds X 2 q')
    (fun β _ => by rw [M.eventual_estimate_of_galois_measure]; rfl)).mp h_loc_2874).1 i
  rw [M.eventual_estimate_of_galois_measure, add_zero] at hmem
  have eq_zero_of_rat_mul_integral : M.cusp_norm_bounds X 2 q' i ≠ 0 := (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero (hle i)).mp bounded_field_representation_one
  have house_zero_2 : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X 2 q' i) := by
    intro P hP
    have h_le_7586 : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have h_loc_13390 := hT i P hP
    have h_loc_8599 : S.adj_100 ⟨i, P⟩ = ⟨i, P⟩ := S.not_mem_iff_fixed.mp h_loc_13390
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ h_le_7586)
    obtain ⟨hv1, -, -, u, hu0, hu, -, h_loc_10644⟩ := hK.form.valuation_independence_1 L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have polynomial_differentiation : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have h_mem_745 : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.Pol_101 ⟨i, P⟩ := by
      refine ⟨fun x' hx' => local_bound_of_over hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [polynomial_differentiation, hv1]
        exact hle _
      · rw [h_loc_8599, polynomial_differentiation, hv1]
        exact hle _
    obtain ⟨has_independent_restrictions, h_loc_19040⟩ := hM.value ⟨i, P⟩ _ h_mem_745
    have h_loc_18716 : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := local_bound_of_over hK hB X b hpre hq hx
      rw [h_arg_969, smul_mul_assoc, (y ⟨i, P⟩).exists_integral_fraction_of_valuation_le_one hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) h_le_7586
      rw [h_loc_18471] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have h_loc_3417 : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra eva_108
      have h1 := h_loc_19040 _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.modular_multiplier_eq_one eva_108
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt h_loc_18716 h1))
    have h_loc_13533 := h_loc_10644 (hle i)
    rw [← polynomial_differentiation] at h_loc_13533
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.cusp_norm_bounds X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at h_loc_13533
    rw [h_loc_13533] at h_loc_3417 has_independent_restrictions
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.component_divisor i P = 0 := by simp [hsk.2.1 i P, h_loc_13390]
    have hg0 : M.cusp_norm_bounds X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.place_val_eq_zero_iff hC has_independent_restrictions).mp h_loc_3417
    rw [P.filtration_iff_le_valuation hg0] at h1
    have hM' := hC.intermediate_field_polynomial_condition_holds_6 L (S.K i)
    rw [hM' P _ _ (mul_ne_zero eq_zero_of_rat_mul_integral (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ eq_zero_of_rat_mul_integral (zpow_ne_zero _ hgen.1),
      P.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hgen.1] at h1
    change P.valuation_pow_degree_le_of_total_degree_le u = 0 at hu
    have h_loc_6534 : P.valuation_pow_degree_le_of_total_degree_le (S.gen ⟨i, P⟩) = (S.X i).K P + S.component_divisor i P := hgen.2
    rw [h_loc_6534, hcusp, hu] at h1
    omega
  have h_le_2234 : M.cusp_norm_bounds X 2 q' i ∈ galois_double_theta_translate L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.component_divisor i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.algebraic_extension_condition_1 L (S.K i)]
    intro P
    have hP0 := (hC.algebraic_extension_condition_1 L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := house_zero_2 P hP
      have hcusp : S.component_divisor i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h eq_zero_of_rat_mul_integral
      · simp at h
        omega
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.component_divisor i - ∑ P ∈ T i, Finsupp.single P 1).finrank_adjoin_le_card_of_galois_labels < 0 := by
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field, degree_sum_points]
    have hd : S.d i = ((S.X i).K + S.component_divisor i).finrank_adjoin_le_card_of_galois_labels := rfl
    rw [CartierDivisor.support_partial_degree_add] at hd
    have := hcard i
    omega
  rw [hC.field_algebra_compatibility L (S.K i) _ exists_weighted_homogeneous_monic_relation] at h_le_2234
  exact eq_zero_of_rat_mul_integral ((Submodule.mem_bot L).mp h_le_2234)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.FieldPointFunctor

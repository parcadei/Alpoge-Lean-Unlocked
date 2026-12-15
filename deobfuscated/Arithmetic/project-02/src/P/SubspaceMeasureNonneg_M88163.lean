import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField
open scoped NNReal

namespace ValuationOverExtension

theorem subspace_measure_nonneg_1 {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ eta_100 x := by
  simp only [eta_100, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem negative_of_coordinate_sum_zero {x : ℝ≥0} (h : 1 < x) : eta_100 x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [eta_100]
  linarith

theorem lt_one_of_multiplier_pos {x : ℝ≥0} (h : 0 < eta_100 x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [eta_100] at h
  linarith

theorem eq_of_ratio_multiplier_eq {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x = eta_100 y) : x = y := by
  simp only [eta_100, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem multiplier_pow (x : ℝ≥0) (n : ℤ) : eta_100 (x ^ n) = n * eta_100 x := by
  simp only [eta_100, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem valuation_eq_exp_neg_order {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold Place_1.valuation_index
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem mem_pole_filtration_iff (N : IterateUpperBound L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem coordinate_mem_span (N : IterateUpperBound L t) : t ∈ N.1 :=
  mem_pole_filtration_iff N (mem_adjoin_simple_self L t)

theorem sub_constant_mem (N : IterateUpperBound L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (coordinate_mem_span N) (mem_pole_filtration_iff N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem absolute_value_constant_le_one (b : AbsoluteValueExtensionPoint L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem exponent_nonneg_of_sub_constant_pos (b : AbsoluteValueExtensionPoint L t) (c : L) (h : 0 < eta_100 (b.1 (t - algebraMap L Ω c))) :
    0 ≤ eta_100 (b.1 t) := by
  apply subspace_measure_nonneg_1
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (lt_one_of_multiplier_pos h).le (absolute_value_constant_le_one b c)

theorem eq_of_valuation_sub_lt_one (b : AbsoluteValueExtensionPoint L t) {c c' : L} (h : 0 < eta_100 (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < eta_100 (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra eva_108
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm eva_108))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (lt_one_of_multiplier_pos h) (lt_one_of_multiplier_pos h')
  exact h2.ne h1

theorem exists_element_of_negative_order (b : AbsoluteValueExtensionPoint L t) (N : IterateUpperBound L t) : ∃ w ∈ N.1, eta_100 (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, coordinate_mem_span N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (sub_constant_mem N c), ?_⟩
    rw [map_inv₀, val_102, hc]
    norm_num

def place_of_absolute_value (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) : Place_1 L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  coefficient_map_eq c := absolute_value_constant_le_one b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := exists_element_of_negative_order b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (subspace_measure_nonneg_1 hle).not_gt hlt

theorem mem_place_iff_abs_le_one (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) (a : N.1) :
    a ∈ (place_of_absolute_value N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem curve_function_field_of_iterate_bound (cl : Bou_101) (hb : TrivialPolynomialReduction L t) (N : IterateUpperBound L t) : IsCurveFunctionField L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : IsCurveFunctionField L L⟮t⟯ := ⟨hb.is_alg_closed_1, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.coefficient_algebra_condition L L⟮t⟯ N.1

theorem exponent_eq_order_mul_uniformizer_exponent (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] (b : AbsoluteValueExtensionPoint L t) (a : N.1)
    (ha : a ≠ 0) : eta_100 (b.1 a) = (place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le a * eta_100 (b.1 (place_of_absolute_value N b).exists_bounded_homogeneous_reduction) := by
  set P := place_of_absolute_value N b
  have wed_100 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.rec_101 cl.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3
  set z := P.exists_bounded_homogeneous_reduction
  set n := P.valuation_pow_degree_le_of_total_degree_le a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ h_loc_8439)
  have polynomial_bound_of_arithmetic_point : P.valuation_pow_degree_le_of_total_degree_le u = 0 := by
    rw [hu, cl.intermediate_field_polynomial_condition_holds_6 L N.1 P _ _ ha (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
    ring
  have hbu : eta_100 (b.1 u) = 0 := by
    have h1 : 0 ≤ eta_100 (b.1 u) := subspace_measure_nonneg_1 ((mem_place_iff_abs_le_one N b u).mp
      ((cl.field_algebra_condition_4 L N.1 P u).mpr ((P.filtration_iff_le_valuation hu0).mpr polynomial_bound_of_arithmetic_point.ge)))
    have h2 : 0 ≤ eta_100 (b.1 (u⁻¹ : N.1)) := subspace_measure_nonneg_1 ((mem_place_iff_abs_le_one N b u⁻¹).mp
      ((cl.field_algebra_condition_4 L N.1 P u⁻¹).mpr ((P.filtration_iff_le_valuation (inv_ne_zero hu0)).mpr
        (by rw [P.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 hu0, polynomial_bound_of_arithmetic_point, neg_zero]))))
    rw [wed_100, map_inv₀, ← wed_100, val_102] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ h_loc_8439, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have coordinate_height_bound_one : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast h_loc_8439)
  rw [hau, wed_100, map_mul, map_zpow₀, ← wed_100, ← wed_100, val_131 hu1 (zpow_ne_zero _ coordinate_height_bound_one), hbu, multiplier_pow]
  ring

theorem uniformizer_exponent_pos (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] (b : AbsoluteValueExtensionPoint L t) :
    0 < eta_100 (b.1 (place_of_absolute_value N b).exists_bounded_homogeneous_reduction) := by
  set P := place_of_absolute_value N b
  have wed_100 : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.rec_101 cl.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3
  have hn : ¬P.finrank_le_sum_local_contributions 0 P.exists_bounded_homogeneous_reduction⁻¹ := by
    rw [P.filtration_iff_le_valuation (inv_ne_zero h_loc_8439), P.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
    norm_num
  have hlt : 1 < b.1 (P.exists_bounded_homogeneous_reduction⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.field_algebra_condition_4 L N.1 P _).mp ((mem_place_iff_abs_le_one N b _).mpr (not_lt.mp h)))
  have h := negative_of_coordinate_sum_zero hlt
  rw [wed_100, map_inv₀, ← wed_100, val_102] at h
  linarith

theorem weight_eq_uniformizer_exponent (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] (b : AbsoluteValueExtensionPoint L t) :
    b.exists_adjoin_coeffs_of_valuation_cover N = eta_100 (b.1 (place_of_absolute_value N b).exists_bounded_homogeneous_reduction) := by
  have hpos := uniformizer_exponent_pos cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (place_of_absolute_value N b).exists_bounded_homogeneous_reduction.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, ratio_multiplier_zero] at hs
    exact lt_irrefl _ hs
  have e : eta_100 (b.1 w) = _ := exponent_eq_order_mul_uniformizer_exponent cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le ⟨w, hw⟩ := by
    by_contra h
    have : ((place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have h_le_1058 : (1 : ℝ) ≤ (place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem coordinate_dichotomy (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] (b : AbsoluteValueExtensionPoint L t) : 0 < b.exists_adjoin_coeffs_of_valuation_cover N := by
  rw [weight_eq_uniformizer_exponent cl N b]
  exact uniformizer_exponent_pos cl N b

theorem valuation_exponent_base_change (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] (b : AbsoluteValueExtensionPoint L t) (a : N.1) :
    eta_100 (b.1 a) = (place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le a * b.exists_adjoin_coeffs_of_valuation_cover N := by
  rw [weight_eq_uniformizer_exponent cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [valuation_eq_exp_neg_order, ratio_multiplier_zero]
  · exact exponent_eq_order_mul_uniformizer_exponent cl N b a ha

theorem pos_of_valuation_extension (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] {b b' : AbsoluteValueExtensionPoint L t}
    (h : place_of_absolute_value N b = place_of_absolute_value N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < eta_100 (b.1 a)) :
    0 < eta_100 (b'.1 a) := by
  have e : eta_100 (b.1 a) = _ := valuation_exponent_base_change cl N b ⟨a, ha⟩
  have e' : eta_100 (b'.1 a) = _ := valuation_exponent_base_change cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := coordinate_dichotomy cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (coordinate_dichotomy cl N b')

theorem coordinate_invariant_of_place_eq (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] {b b' : AbsoluteValueExtensionPoint L t}
    (h : place_of_absolute_value N b = place_of_absolute_value N b') : b.exists_adjoin_coeffs_of_valuation_cover N = b'.exists_adjoin_coeffs_of_valuation_cover N := by
  obtain ⟨w, hw, hww, eva_108⟩ : ∃ w ∈ N.1, eta_100 (b.1 w) = eta_100 (b'.1 w) ∧ eta_100 (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, coordinate_mem_span N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := exponent_nonneg_of_sub_constant_pos b c2 (pos_of_valuation_extension cl N h.symm (sub_constant_mem N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := exponent_nonneg_of_sub_constant_pos b' c1 (pos_of_valuation_extension cl N h (sub_constant_mem N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := pos_of_valuation_extension cl N h (sub_constant_mem N c1) (by rw [h1]; norm_num)
      have hc := eq_of_valuation_sub_lt_one b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, sub_constant_mem N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : eta_100 (b.1 w) = _ := valuation_exponent_base_change cl N b ⟨w, hw⟩
  have e' : eta_100 (b'.1 w) = _ := valuation_exponent_base_change cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((place_of_absolute_value N b).valuation_pow_degree_le_of_total_degree_le ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at eva_108
    exact eva_108 rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem same_power_classes_of_place_eq (cl : Bou_101) (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] {b b' : AbsoluteValueExtensionPoint L t}
    (h : place_of_absolute_value N b = place_of_absolute_value N b') : AbsoluteValueExtensionPoint.SamePowerClasses N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : eta_100 (b.1 a) = _ := valuation_exponent_base_change cl N b ⟨a, ha⟩
    have e' : eta_100 (b'.1 a) = _ := valuation_exponent_base_change cl N b' ⟨a, ha⟩
    rw [← h, ← coordinate_invariant_of_place_eq cl N h] at e'
    exact eq_of_ratio_multiplier_eq ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem place_eq_of_same_power_classes (N : IterateUpperBound L t) [IsCurveFunctionField L N.1] {b b' : AbsoluteValueExtensionPoint L t} (h : AbsoluteValueExtensionPoint.SamePowerClasses N b b') :
    place_of_absolute_value N b = place_of_absolute_value N b' :=
  Place_1.function_ext (ValuationSubring.ext _ _ fun a => by
    rw [mem_place_iff_abs_le_one, mem_place_iff_abs_le_one, h a a.2])

end ValuationOverExtension

open ValuationOverExtension in
theorem intermediate_field_valuation_criterion_7 : common_valuation_integrality_condition := by
  intro cl hE L Ω _ _ _ t hb N
  have := curve_function_field_of_iterate_bound cl hb N
  refine ⟨this, place_of_absolute_value N, ?_, fun b b' => ⟨same_power_classes_of_place_eq cl N, place_eq_of_same_power_classes N⟩, valuation_exponent_base_change cl N⟩
  intro P
  obtain ⟨b, h_le_4639⟩ := hE L Ω t hb N P
  exact ⟨b, Place_1.function_ext (ValuationSubring.ext _ _ fun a => (mem_place_iff_abs_le_one N b a).trans (h_le_4639 a))⟩

end w_arith.IntermediateFieldIndependence_2

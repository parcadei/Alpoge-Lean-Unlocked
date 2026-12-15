import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace prime_ideal_step_has_independent_columns

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}

theorem section_parameter_value_eq_one (hM : LocalSectionSlopeCondition b M) (β : S.monodromy_comparison_condition) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero h1.2.1]
  intro h0
  rw [h0, Place_1.valuation_eq_exp_neg_order] at h2
  exact zero_ne_one h2

theorem right_coordinate_ne_zero (hM : LocalSectionSlopeCondition b M) (β : S.monodromy_comparison_condition) : M.par β ≠ 0 := by
  intro h0
  have h := section_parameter_value_eq_one hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem adjoint_pair_values (hM : LocalSectionSlopeCondition b M) {β : S.monodromy_comparison_condition} {c : Ω}
    (hc : M.par β * M.par (S.adj_100 β) = algebraMap Ω F c) :
    M.v (S.adj_100 β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.adj_100 β)) = b c := by
  have e1 := congrArg (M.v (S.adj_100 β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.toCompatibleValuationReductions.ext, section_parameter_value_eq_one hM (S.adj_100 β), mul_one] at e1
  rw [map_mul, hM.toCompatibleValuationReductions.ext, section_parameter_value_eq_one hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem eq_of_ratio_multiplier_eq {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x = eta_100 y) : x = y :=
  le_antisymm ((multiplier_le_iff hy hx).mp h.ge) ((multiplier_le_iff hx hy).mp h.le)

theorem prime_ideal_extension_step (hM : LocalSectionSlopeCondition b M) (s : S.ι → Ω) (k : S.monodromy_comparison_condition → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.filtration_data_of_injective_cast, eta_100 (b (s (S.adj_100 β).1)) - eta_100 (b (s β.1)) = k β * M.sum_nat_abs_coeff_le β)
    {β : S.monodromy_comparison_condition} (hβ : β ∈ S.filtration_data_of_injective_cast) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.adj_100 β) = algebraMap Ω F c) :
    k (S.adj_100 β) = -k β ∧ b (s (S.adj_100 β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := adjoint_pair_values hM hc
  have analytic_polynomial_condition_of_special_linear : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have level_ne_one : M.sum_nat_abs_coeff_le β = eta_100 (b c) := by unfold AnalyticLocalSection.sum_nat_abs_coeff_le; rw [e1]
  have exc_100 : M.sum_nat_abs_coeff_le (S.adj_100 β) = eta_100 (b c) := by unfold AnalyticLocalSection.sum_nat_abs_coeff_le; rw [S.pointwise_refl_eq_1, e2]
  have hpos : 0 < eta_100 (b c) := (ratio_multiplier_pos_iff analytic_polynomial_condition_of_special_linear).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.adj_100 β) (S.adjoint_mem_iff.mpr hβ)
  rw [S.pointwise_refl_eq_1, exc_100] at h2
  rw [level_ne_one] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.adj_100 β) + k β : ℤ) : ℝ) * eta_100 (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.adj_100 β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.adj_100 β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.adj_100 β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine eq_of_ratio_multiplier_eq hj (mul_ne_zero hi (zpow_ne_zero _ analytic_polynomial_condition_of_special_linear)) ?_
    rw [val_131 hi (zpow_ne_zero _ analytic_polynomial_condition_of_special_linear), multiplier_pow]
    linarith

theorem height_pow (Kv : M.toResidueValuationFamily.NormalLevelSubgroup b) (β : S.monodromy_comparison_condition) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.height_estimate_of_quartic_duplication Ω β (a ^ n) = n * M.height_estimate_of_quartic_duplication Ω β a := by
  have h1 : M.height_estimate_of_quartic_duplication Ω β 1 = 0 := by simpa using Kv.even_height_inequalities_zero β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.height_estimate_of_quartic_duplication Ω β (a ^ m) = m * M.height_estimate_of_quartic_duplication Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.translate_arithmetic_action β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.translate_arithmetic_action β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section CompatiblePairingCone

variable {s : S.ι → Ω} {k : S.monodromy_comparison_condition → ℤ} {G : S.monodromy_comparison_condition → F}

theorem parameter_power_ne_zero (hM : LocalSectionSlopeCondition b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) (β : S.monodromy_comparison_condition) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (right_coordinate_ne_zero hM β)
  · exact one_ne_zero

theorem valuation_section_eq_slope (hM : LocalSectionSlopeCondition b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) (β : S.monodromy_comparison_condition) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.toCompatibleValuationReductions.valuation_smul]
  split_ifs
  · rw [map_zpow₀, section_parameter_value_eq_one hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem exponent_eq_zero_of_over [IsCurveFunctionField Ω F] (hC : Bou_101) (hM : LocalSectionSlopeCondition b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) {x : Place_1 Ω F}
    {β : S.monodromy_comparison_condition} (hx : M.Over x β) : x.valuation_pow_degree_le_of_total_degree_le (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.adj_100 β)).1.1 x (M.over_transform_iff.mpr hx)
    rw [x.filtration_iff_le_valuation (right_coordinate_ne_zero hM β)] at g1
    rw [x.filtration_iff_le_valuation (right_coordinate_ne_zero hM (S.adj_100 β))] at g2
    have e := congrArg x.valuation_pow_degree_le_of_total_degree_le hc
    rw [hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ (right_coordinate_ne_zero hM _) (right_coordinate_ne_zero hM _), hC.field_algebra_condition Ω F x c hc0] at e
    rw [x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (right_coordinate_ne_zero hM β)]
    have h0 : x.valuation_pow_degree_le_of_total_degree_le (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6

theorem fiber_compatibility_and_weight [IsCurveFunctionField Ω F] (hC : Bou_101) (hM : LocalSectionSlopeCondition b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.filtration_data_of_injective_cast, eta_100 (b (s (S.adj_100 β).1)) - eta_100 (b (s β.1)) = k β * M.sum_nat_abs_coeff_le β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) (β : S.monodromy_comparison_condition) :
    G (S.adj_100 β) / G β ∈ M.Pol_101 β := by
  by_cases hβ : β ∈ S.filtration_data_of_injective_cast
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨h_loc_19498, hbs⟩ := prime_ideal_extension_step hM s k hs hk hβ hc0 hc1 hc
    have hp := right_coordinate_ne_zero hM β
    have hq : M.par (S.adj_100 β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.adj_100 β) / G β = algebraMap Ω F (s (S.adj_100 β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.adj_100 β), hG β, ite_eq_left (S.adjoint_mem_iff.mpr hβ), ite_eq_left hβ, h_loc_19498, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β (le_of_eq ?_)
    have analytic_polynomial_condition_of_special_linear : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ analytic_polynomial_condition_of_special_linear), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.not_mem_iff_fixed.mp hβ
    rw [ho, div_self (parameter_power_ne_zero hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β (by rw [map_one])

theorem local_exponent_eq_indicator (hM : LocalSectionSlopeCondition b M) (Kv : M.toResidueValuationFamily.NormalLevelSubgroup b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) (β : S.monodromy_comparison_condition) :
    M.height_estimate_of_quartic_duplication Ω β (G β) = if β ∈ S.filtration_data_of_injective_cast then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.translate_arithmetic_action β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (right_coordinate_ne_zero hM β)),
      Kv.even_height_inequalities_zero β _ (hs _), zero_add, height_pow Kv β (right_coordinate_ne_zero hM β)]
    have h1 : M.height_estimate_of_quartic_duplication Ω β (M.par β) = 1 := by
      rw [Kv.eq_dehomogenization_of_homogeneous_iff β (M.par β) 1 (by rw [one_smul]; exact section_parameter_value_eq_one hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.even_height_inequalities_zero β _ (hs _)]

theorem valuation_exponent_eq_neg_sum (hM : LocalSectionSlopeCondition b M) (Kv : M.toResidueValuationFamily.NormalLevelSubgroup b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) (i : S.ι) :
    valuation_exponent M G i = -∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, k β := by
  set T := S.filtration_data_of_injective_cast.filter (fun β : S.monodromy_comparison_condition => β.1 = i) with hT
  have hf : ∀ P, -M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast then k ⟨i, P⟩ else 0) := fun P => by
    rw [local_exponent_eq_indicator hM Kv hs hG]
  have hsub : Function.support (fun P => -M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => Place_1 L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.height_estimate_of_quartic_duplication Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => Place_1 L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have wed_100 : ∀ P, coordinate_divisor M G i P = -(if (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ S.filtration_data_of_injective_cast then k ⟨i, P⟩ else 0) :=
    fun P => by unfold coordinate_divisor; rw [CartierDivisor.divisor_of_function_apply _ hfin, hf]
  have hsupp : (coordinate_divisor M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => Place_1 L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, wed_100, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => Place_1 L (S.K j)) i)
        sigma_mk_injective.injOn,
      coordinate_divisor M G i P = (fun β : S.monodromy_comparison_condition => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [wed_100, ite_eq_left hP.1]
  unfold valuation_exponent CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.monodromy_comparison_condition => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem coordinate_weight_eq_1 (hC : Bou_101) (hM : LocalSectionSlopeCondition b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ k β else 1) (i : S.ι) :
    coordinate_value_sup M G i = b (s i) := by
  have := hC.algebraic_field_condition_1 L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => valuation_section_eq_slope hM hG ⟨i, P⟩
  unfold coordinate_value_sup
  simp only [h]
  exact ciSup_const

end CompatiblePairingCone

end prime_ideal_step_has_independent_columns

theorem prime_ideal_step_has_independent_columns : has_independent_columns := by
  intro exists_map_of_projective_relations _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := exists_map_of_projective_relations.has_100
  have Kv := exists_map_of_projective_relations.normal_level_of_local_section hB hM
  have hz : ∀ x : Place_1 Ω F, -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) = 0 := fun x => by
    rw [prime_ideal_step_has_independent_columns.exponent_eq_zero_of_over hC hM hs hG (M.over_specialization x), neg_zero]
  refine ⟨⟨prime_ideal_step_has_independent_columns.parameter_power_ne_zero hM hs hG, prime_ideal_step_has_independent_columns.fiber_compatibility_and_weight hC hM hs hk hG,
    fun i P P' => (prime_ideal_step_has_independent_columns.valuation_section_eq_slope hM hG ⟨i, P⟩).trans (prime_ideal_step_has_independent_columns.valuation_section_eq_slope hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (prime_ideal_step_has_independent_columns.exponent_eq_zero_of_over hC hM hs hG (M.over_specialization x))⟩,
    ?_, fun i => ⟨prime_ideal_step_has_independent_columns.coordinate_weight_eq_1 hC hM hG i, prime_ideal_step_has_independent_columns.valuation_exponent_eq_neg_sum hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : Place_1 Ω F => -x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold height_ratio_le
  rw [CartierDivisor.divisor_of_function_apply _ hfin, hz]
  simp

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound

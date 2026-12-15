module
public import P.AlgebraicRelationOfCofiniteSpecializat_M82466
import P.ValLeVal_M50206

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace ExtendedRealBounds
open Con_101 IterateGrowthBounds
variable {K : Type} [Field K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

theorem orbit_scale_recurrence (Λ : ThresholdIndexedPath K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [ThresholdIndexedPath.Q, ThresholdIndexedPath.Q, pow_succ', Nat.cast_mul]

theorem orbit_scale_pos (Λ : ThresholdIndexedPath K) (f : ℕ) : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.re_quadratic_form_pos f)

theorem derivation_complement_of_bracket (s : OnePoint K) : (projective_point_matrix s).det ≠ 0 := by
  rw [det_projective_point_matrix]; exact one_ne_zero

theorem coordinate_derivation_bound (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) : (𝔟.pull Λ).coefficient_bound_of_algebraic_independence / Λ.Q (f + 1) = 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.pull_invariants_and_degree Λ).2.2, orbit_scale_recurrence, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem backward_weight_smul (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).backward_orbit_weight_1 Λ (f + 1) s z = 𝔟.backward_orbit_weight_1 Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, orbit_scale_recurrence, mul_smul, SaturatedSiegelFamilyData.coordinate_derivation_estimates, Λ.specialization_succ_compatibility, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem of_real_add_to_real {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem exists_common_number_field {f g : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.coefficient_bound_of_algebraic_independence / Λ.Q g = 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ∧ ∀ s z, 𝔠.backward_orbit_weight_1 Λ g s z = 𝔟.backward_orbit_weight_1 Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_invariants_and_degree Λ).2.1.2 hc, (gen_pull_succ g hc).trans e, (coordinate_derivation_bound 𝔠 g).trans d,
      fun s z => (backward_weight_smul 𝔠 g s z).trans (c s z)⟩

theorem generator_bound_iff_product_le {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {ε : ℝ} :
    SquareCornerBounds Λ x.1 f 𝔟 ε ↔ is_term_conditional_prod x (gen Λ f 𝔟 h) ≤ ε := by
  rw [IterateGrowthBounds.product_bound_iff]; exact and_iff_right h

theorem specialization_eq_const_model (S : M.Sub Unit) : algebraic_relation_of_cofinite_specializations Λ S = gen Λ 0 (SaturatedSiegelFamilyData.const S) (SaturatedSiegelFamilyData.const_condition_and_bound S).1 :=
    IterateGrowthBounds.ext fun _ => (SaturatedSiegelFamilyData.const_fiber S _).symm

def iterate_growth_threshold (x : IterateGrowthBounds Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (_ : SquareCornerBounds Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f)

omit [Infinite K] in
theorem valuation_control_of_series_evaluation (x : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence x = ⨆ ε ∈ Set.Ioi (0 : ℝ), iterate_growth_threshold x ε := rfl

theorem iterate_coefficient_bound {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {h : 𝔟.polynomial_measure_principle} {ε : ℝ} (mab_100 : is_term_conditional_prod x (gen Λ f 𝔟 h) ≤ ε) :
    iterate_growth_threshold x ε ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) := by
  unfold iterate_growth_threshold; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((generator_bound_iff_product_le h).2 mab_100) le_rfl)

theorem generator_bound_le_div (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : coefficient_bound_of_algebraic_independence (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) := by
  rw [valuation_control_of_series_evaluation]; exact iSup₂_le fun ε hε => iterate_coefficient_bound ((controlled_product_self _).le.trans (le_of_lt hε))

theorem integral_polynomial_extension_lemma (x : IterateGrowthBounds Λ M) (hx : coefficient_bound_of_algebraic_independence x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, is_term_conditional_prod x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.coefficient_bound_of_algebraic_independence / Λ.Q g ≤ (coefficient_bound_of_algebraic_independence x).toReal + ε := by
  have le : iterate_growth_threshold x ε ≤ coefficient_bound_of_algebraic_independence x := by rw [valuation_control_of_series_evaluation]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : iterate_growth_threshold x ε < ENNReal.ofReal ((coefficient_bound_of_algebraic_independence x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [iterate_growth_threshold, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := exists_common_number_field n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (generator_bound_iff_product_le n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

theorem coefficient_bound_of_arbitrary_error {x : IterateGrowthBounds Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, is_term_conditional_prod x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ c + ε) : coefficient_bound_of_algebraic_independence x ≤ ENNReal.ofReal c := by
  rw [valuation_control_of_series_evaluation]
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc iterate_growth_threshold x ε ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) := iterate_coefficient_bound (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem bound_of_tendsto (x : ℕ → IterateGrowthBounds Λ M) (y : IterateGrowthBounds Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => is_term_conditional_prod (x i) y) atTop (𝓝 0))
    (hc : ∀ i, coefficient_bound_of_algebraic_independence (x i) ≤ c) : coefficient_bound_of_algebraic_independence y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine coefficient_bound_of_arbitrary_error fun ε hε => ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (integral_polynomial_extension_lemma (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [symm_rel_triangle y (x i) (gen Λ f 𝔟 hb), controlled_product_with_indicator_comm y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

theorem coefficient_bound_add_error {u v : IterateGrowthBounds Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, is_term_conditional_prod u (gen Λ f 𝔞 ha) ≤ ε ∧ is_term_conditional_prod v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.coefficient_bound_of_algebraic_independence / Λ.Q f + 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f + r ≤ c + ε) : coefficient_bound_of_algebraic_independence u + coefficient_bound_of_algebraic_independence v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ δ ∈ Set.Ioi (0 : ℝ),
      iterate_growth_threshold u ε + ENNReal.ofReal r + iterate_growth_threshold v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, integral_field_realization_norm_of_coords, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.algebraic_independence_coefficient_bound_nonneg (orbit_scale_pos Λ f).le
    have exi_122 := div_nonneg 𝔟.algebraic_independence_coefficient_bound_nonneg (orbit_scale_pos Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.coefficient_bound_of_algebraic_independence / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) := by
          gcongr
          exacts [iterate_coefficient_bound (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            iterate_coefficient_bound (integral_field_realization_norm_of_coords.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.coefficient_bound_of_algebraic_independence / Λ.Q f + 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) exi_122,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [valuation_control_of_series_evaluation, valuation_control_of_series_evaluation, add_right_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi key

theorem controlled_product_sup_bound {x y : IterateGrowthBounds Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedSiegelFamilyData M} {ha : 𝔞.polynomial_measure_principle} {hb : 𝔟.polynomial_measure_principle} {η : ℝ}
    (mem_succ_of_bounded_iteration : is_term_conditional_prod x (gen Λ f 𝔞 ha) ≤ η) (ny : is_term_conditional_prod y (gen Λ f 𝔟 hb) ≤ η) :
    is_term_conditional_prod (x ⊔ y) (gen Λ f _ (ha.polynomial_matrix_induction_step hb)) ≤ 2 * η ∧ is_term_conditional_prod (x ⊓ y) (gen Λ f _ (ha.log_quadratic_bound hb)) ≤ 2 * η := by
  rw [gen_union_eq_sup f ha hb, gen_eq_inf f ha hb]
  have h1 : is_term_conditional_prod (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + is_term_conditional_prod (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      is_term_conditional_prod x (gen Λ f 𝔞 ha) + is_term_conditional_prod y (gen Λ f 𝔟 hb) := indicator_product_subadditivity _ _ _ _
  have h2 : is_term_conditional_prod x (gen Λ f 𝔞 ha) + is_term_conditional_prod y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add mem_succ_of_bounded_iteration ny
  exact ⟨(le_add_of_nonneg_right (controlled_product_nonneg_1 _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (controlled_product_nonneg_1 _ _)).trans (h1.trans h2)⟩

theorem coefficient_bound_add_le (x y : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) ≤ coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y := by
  rcases eq_or_ne (coefficient_bound_of_algebraic_independence x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (coefficient_bound_of_algebraic_independence y) ∞ with hy | hy; · simp [hy]
  suffices H : coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((coefficient_bound_of_algebraic_independence x).toReal + (coefficient_bound_of_algebraic_independence y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, of_real_add_to_real hx hy] at H
  refine coefficient_bound_add_error le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, nonarchimedean_sum_le_one_mul, adjoin_bound_of_polynomial_relation⟩, 𝔟, hb, nb, pulled_back_operator_condition⟩ :=
    ((integral_polynomial_extension_lemma x hx (half_pos hε)).and (integral_polynomial_extension_lemma y hy (half_pos hε))).exists
  have hd : (𝔞.polynomial_matrix_induction_step 𝔟).coefficient_bound_of_algebraic_independence + (𝔞.log_quadratic_bound 𝔟).coefficient_bound_of_algebraic_independence ≤ 𝔞.coefficient_bound_of_algebraic_independence + 𝔟.coefficient_bound_of_algebraic_independence := by simpa using SaturatedSiegelFamilyData.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (orbit_scale_pos Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.polynomial_matrix_induction_step hb, ha.log_quadratic_bound hb, ?_, ?_, by linarith⟩
  · linarith [(controlled_product_sup_bound nonarchimedean_sum_le_one_mul nb).1]
  · linarith [(controlled_product_sup_bound nonarchimedean_sum_le_one_mul nb).2]

theorem val_inf_le_add_of_compl (x y : IterateGrowthBounds Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) := by
  rw [← eval_aeval_eq s (x ⊓ y)]
  exact val_mono (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))

theorem drop (x y : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) (T : Finset (OnePoint K)) :
    coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y := by
  rcases eq_or_ne (coefficient_bound_of_algebraic_independence x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (coefficient_bound_of_algebraic_independence y) ∞ with hy | hy; · simp [hy]
  have tendsto_inv_pow_at_top_zero : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) :=
    fun s _ => sub_nonneg.2 (val_inf_le_add_of_compl x y s)
  rw [← ENNReal.ofReal_sum_of_nonneg tendsto_inv_pow_at_top_zero, ← of_real_add_to_real hx hy]
  refine coefficient_bound_add_error (Finset.sum_nonneg tendsto_inv_pow_at_top_zero) fun ε hε => ?_
  have hε' : (4 * (T.card : ℝ) + 2) * (ε / (4 * T.card + 2)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  set δ := ε / (4 * (T.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have h2 : 2 * δ ≤ ε := by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  obtain ⟨f, ⟨𝔞, ha, nonarchimedean_sum_le_one_mul, adjoin_bound_of_polynomial_relation⟩, 𝔟, hb, nb, pulled_back_operator_condition⟩ :=
    ((integral_polynomial_extension_lemma x hx hδ).and (integral_polynomial_extension_lemma y hy hδ)).exists
  have hj := controlled_product_sup_bound nonarchimedean_sum_le_one_mul nb
  have hs : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (Fin_101.eta_100 (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊓ 𝔟.exi_113 (field_range_le_of_ratios_generate s)) - (𝔞.log_quadratic_bound 𝔟).exi_111) + 4 * δ := by
    intro s _
    have e1 := (IterateGrowthBounds.product_bound_iff _ _ _).1 nonarchimedean_sum_le_one_mul s
    have e2 := (IterateGrowthBounds.product_bound_iff _ _ _).1 nb s
    change is_term_conditional_prod (x.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate ((ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K).coordinate_derivative_of_simple_root f s))) ≤ δ at e1
    change is_term_conditional_prod (y.1 s) (𝔟.exi_113 (field_range_le_of_ratios_generate ((ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K).coordinate_derivative_of_simple_root f s))) ≤ δ at e2
    rw [ThresholdIndexedPath.specialization_eq_self] at e1 e2
    have spe_100 := indicator_product_subadditivity (x.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate s)) (y.1 s) (𝔟.exi_113 (field_range_le_of_ratios_generate s))
    have finite_prime_condition_of_max_valuation_diff := abs_le.1 (abs_val_sub_le_controlled_product (x.1 s ⊓ y.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊓ 𝔟.exi_113 (field_range_le_of_ratios_generate s)))
    have integral_polynomial_hypothesis_of_aux_conditions := abs_le.1 (abs_val_sub_le_controlled_product (x ⊓ y) (gen (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) f _ (ha.log_quadratic_bound hb)))
    have eval_zero_combination_eq_sq := controlled_product_nonneg_1 (x.1 s ⊔ y.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊔ 𝔟.exi_113 (field_range_le_of_ratios_generate s))
    rw [column_weight_eq_exp] at integral_polynomial_hypothesis_of_aux_conditions
    change _ ≤ val (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊓ 𝔟.exi_113 (field_range_le_of_ratios_generate s)) - _ + _
    linarith [hj.2]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hd := SaturatedSiegelFamilyData.drop ha hb T
  simp only [ThresholdIndexedPath.valuation_model_weight_one, NNReal.coe_one, div_one] at adjoin_bound_of_polynomial_relation pulled_back_operator_condition ⊢
  exact ⟨f, _, _, ha.polynomial_matrix_induction_step hb, ha.log_quadratic_bound hb, hj.1.trans h2, hj.2.trans h2, by linarith⟩

end ExtendedRealBounds
end weighted_atlas_transform
end Ari_102

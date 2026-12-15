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
  simp [ThresholdIndexedPath.Q, pow_succ']

theorem orbit_scale_pos (Λ : ThresholdIndexedPath K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.re_quadratic_form_pos f

theorem derivation_complement_of_bracket (s : OnePoint K) : (projective_point_matrix s).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero

theorem coordinate_derivation_bound (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) : (𝔟.pull Λ).coefficient_bound_of_algebraic_independence / Λ.Q (f + 1) = 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pull_invariants_and_degree Λ).2.2, orbit_scale_recurrence, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem backward_weight_smul (𝔟 : SaturatedSiegelFamilyData M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).backward_orbit_weight_1 Λ (f + 1) s z = 𝔟.backward_orbit_weight_1 Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, orbit_scale_recurrence, mul_smul, SaturatedSiegelFamilyData.coordinate_derivation_estimates, ThresholdIndexedPath.specialization_succ_compatibility, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem exists_common_number_field {f g : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.coefficient_bound_of_algebraic_independence / Λ.Q g = 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ∧ ∀ s z, 𝔠.backward_orbit_weight_1 Λ g s z = 𝔟.backward_orbit_weight_1 Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (gen_pull_succ _ hc).trans e, (coordinate_derivation_bound 𝔠 _).trans deg,
      fun s z => (backward_weight_smul 𝔠 _ s z).trans (con s z)⟩

theorem generator_bound_iff_product_le {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {ε : ℝ} :
    SquareCornerBounds Λ x.1 f 𝔟 ε ↔ is_term_conditional_prod x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (product_bound_iff x (gen Λ f 𝔟 h) ε).symm

theorem specialization_eq_const_model (S : M.Sub Unit) : algebraic_relation_of_cofinite_specializations Λ S = gen Λ 0 (SaturatedSiegelFamilyData.const S) (SaturatedSiegelFamilyData.const_condition_and_bound S).1 :=
  IterateGrowthBounds.ext fun _ => (SaturatedSiegelFamilyData.const_fiber S _).symm

def iterate_growth_threshold (x : IterateGrowthBounds Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (_ : SquareCornerBounds Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f)

omit [Infinite K] in
theorem valuation_control_of_series_evaluation (x : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence x = ⨆ ε ∈ Set.Ioi (0 : ℝ), iterate_growth_threshold x ε := rfl

theorem iterate_coefficient_bound {x : IterateGrowthBounds Λ M} {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {h : 𝔟.polynomial_measure_principle} {ε : ℝ} (mab_100 : is_term_conditional_prod x (gen Λ f 𝔟 h) ≤ ε) :
    iterate_growth_threshold x ε ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((generator_bound_iff_product_le h).2 mab_100) le_rfl))

theorem generator_bound_le_div (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : coefficient_bound_of_algebraic_independence (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) :=
  iSup₂_le fun _ hε => iterate_coefficient_bound (h := h) ((controlled_product_self _).trans_le hε.le)

theorem integral_polynomial_extension_lemma (x : IterateGrowthBounds Λ M) (hx : coefficient_bound_of_algebraic_independence x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, is_term_conditional_prod x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.coefficient_bound_of_algebraic_independence / Λ.Q g ≤ (coefficient_bound_of_algebraic_independence x).toReal + ε := by
  have lt : iterate_growth_threshold x ε < ENNReal.ofReal ((coefficient_bound_of_algebraic_independence x).toReal + ε) :=
    calc iterate_growth_threshold x ε ≤ coefficient_bound_of_algebraic_independence x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (coefficient_bound_of_algebraic_independence x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [iterate_growth_threshold, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, mab_100, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, total_degree_le_twice, -⟩ := exists_common_number_field (Λ := Λ) mab_100.1 hg
  exact ⟨𝔠, hc, e ▸ (generator_bound_iff_product_le mab_100.1).1 mab_100,
    total_degree_le_twice ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem coefficient_bound_of_arbitrary_error {x : IterateGrowthBounds Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, is_term_conditional_prod x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ c + ε) : coefficient_bound_of_algebraic_independence x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, mab_100, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc iterate_growth_threshold x ε ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) := iterate_coefficient_bound (mab_100.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem bound_of_tendsto (x : ℕ → IterateGrowthBounds Λ M) (y : IterateGrowthBounds Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => is_term_conditional_prod (x i) y) atTop (𝓝 0))
    (hc : ∀ i, coefficient_bound_of_algebraic_independence (x i) ≤ c) : coefficient_bound_of_algebraic_independence y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (coefficient_bound_of_arbitrary_error fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, mab_100, deg⟩ := (integral_polynomial_extension_lemma (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [symm_rel_triangle y (x i) (gen Λ f 𝔟 hb), controlled_product_with_indicator_comm y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem coefficient_bound_add_error {u v : IterateGrowthBounds Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, is_term_conditional_prod u (gen Λ f 𝔞 ha) ≤ ε ∧ is_term_conditional_prod v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.coefficient_bound_of_algebraic_independence / Λ.Q f + 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f + r ≤ c + ε) : coefficient_bound_of_algebraic_independence u + coefficient_bound_of_algebraic_independence v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [valuation_control_of_series_evaluation, valuation_control_of_series_evaluation, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, integral_field_realization_norm_of_coords, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have depth_mul_dist_le := div_nonneg 𝔞.algebraic_independence_coefficient_bound_nonneg (orbit_scale_pos Λ f).le
  have h_loc_701 := div_nonneg 𝔟.algebraic_independence_coefficient_bound_nonneg (orbit_scale_pos Λ f).le
  calc iterate_growth_threshold v ε' + (iterate_growth_threshold u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) + (ENNReal.ofReal (𝔞.coefficient_bound_of_algebraic_independence / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (iterate_coefficient_bound (integral_field_realization_norm_of_coords.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (iterate_coefficient_bound (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f + (𝔞.coefficient_bound_of_algebraic_independence / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add h_loc_701 (add_nonneg depth_mul_dist_le hr), ENNReal.ofReal_add depth_mul_dist_le hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem controlled_product_sup_bound {x y : IterateGrowthBounds Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedSiegelFamilyData M} {ha : 𝔞.polynomial_measure_principle} {hb : 𝔟.polynomial_measure_principle} {η : ℝ}
    (mem_succ_of_bounded_iteration : is_term_conditional_prod x (gen Λ f 𝔞 ha) ≤ η) (ny : is_term_conditional_prod y (gen Λ f 𝔟 hb) ≤ η) :
    is_term_conditional_prod (x ⊔ y) (gen Λ f _ (ha.polynomial_matrix_induction_step hb)) ≤ 2 * η ∧ is_term_conditional_prod (x ⊓ y) (gen Λ f _ (ha.log_quadratic_bound hb)) ≤ 2 * η := by
  have := indicator_product_subadditivity x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen_union_eq_sup, ← gen_eq_inf] at this
  constructor <;> linarith [controlled_product_nonneg_1 (x ⊔ y) (gen Λ f _ (ha.polynomial_matrix_induction_step hb)), controlled_product_nonneg_1 (x ⊓ y) (gen Λ f _ (ha.log_quadratic_bound hb))]

omit [Infinite K] in
private theorem of_real_add_to_real {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem coefficient_bound_add_le (x y : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) ≤ coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y := by
  rcases eq_or_ne (coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← of_real_add_to_real hx hy, ← add_zero (coefficient_bound_of_algebraic_independence (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine coefficient_bound_add_error le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, mem_succ_of_bounded_iteration, has_deriv_at_linear_exp_action⟩, 𝔟, hb, ny, exists_gl_of_dyadic_inverse⟩ :=
    ((integral_polynomial_extension_lemma x hx (half_pos hε)).and (integral_polynomial_extension_lemma y hy (half_pos hε))).exists
  obtain ⟨off_diagonal_entry_eq_zero, integral_matrix_hypotheses_of_growth⟩ := controlled_product_sup_bound mem_succ_of_bounded_iteration ny
  have drop := div_le_div_of_nonneg_right (SaturatedSiegelFamilyData.drop ha hb ∅) (orbit_scale_pos Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem val_inf_le_add_of_compl (x y : IterateGrowthBounds Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (eval_aeval_eq s _).ge.trans (val_mono ((ev s).monotone.map_inf_le x y))

theorem drop (x y : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) (T : Finset (OnePoint K)) :
    coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y := by
  rcases eq_or_ne (coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (val_inf_le_add_of_compl x y s)
  rw [← of_real_add_to_real hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine coefficient_bound_add_error (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, mem_succ_of_bounded_iteration, has_deriv_at_linear_exp_action⟩, 𝔟, hb, ny, exists_gl_of_dyadic_inverse⟩ := ((integral_polynomial_extension_lemma x hx hη).and (integral_polynomial_extension_lemma y hy hη)).exists
  obtain ⟨off_diagonal_entry_eq_zero, integral_matrix_hypotheses_of_growth⟩ := controlled_product_sup_bound mem_succ_of_bounded_iteration ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (Fin_101.eta_100 (M := M) (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊓ 𝔟.exi_113 (field_range_le_of_ratios_generate s)) - (𝔞.log_quadratic_bound 𝔟).exi_111) + 4 * η := fun s _ => by
    have h₁ := (product_bound_iff ..).1 mem_succ_of_bounded_iteration s
    have h₂ := (product_bound_iff ..).1 ny s
    simp only [gen, SaturatedSiegelFamilyData.at, ThresholdIndexedPath.specialization_eq_self] at h₁ h₂
    have h₃ := indicator_product_subadditivity (x.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate s)) (y.1 s) (𝔟.exi_113 (field_range_le_of_ratios_generate s))
    have h₄ := (abs_le.1 (abs_val_sub_le_controlled_product (x.1 s ⊓ y.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊓ 𝔟.exi_113 (field_range_le_of_ratios_generate s)))).2
    have h₅ := (abs_le.1 ((abs_val_sub_le_controlled_product _ _).trans integral_matrix_hypotheses_of_growth)).1
    rw [column_weight_eq_exp] at h₅
    rw [← Fin_101.val_eq_ratio_multiplier]
    linarith [controlled_product_nonneg_1 (x.1 s ⊔ y.1 s) (𝔞.exi_113 (field_range_le_of_ratios_generate s) ⊔ 𝔟.exi_113 (field_range_le_of_ratios_generate s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, off_diagonal_entry_eq_zero.trans (by linarith), integral_matrix_hypotheses_of_growth.trans (by linarith), ?_⟩
  simp only [ThresholdIndexedPath.valuation_model_weight_one, NNReal.coe_one, div_one] at has_deriv_at_linear_exp_action exists_gl_of_dyadic_inverse ⊢
  linarith [SaturatedSiegelFamilyData.drop ha hb T]

end ExtendedRealBounds
end weighted_atlas_transform
end Ari_102

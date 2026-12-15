module

public import P.ExistsBoundedEliminantOfInvariantFamil_M83550
public import P.LoPosAndLe_M07637

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

abbrev EquivariantPeriodMap (G : ReductionCompatible W j) (G' : ReductionCompatible W (j + 1)) (α : ℝ≥0) : ReductionCompatible W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem indicator_weight_alternative (h : HomogeneousEliminationData p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * window_indicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (complex_expansion_criterion k γ μ : ℝ) = (k * α * lo η l - μ) * window_indicator η l μ ∧
      (galois_character_induction γ μ : ℝ) = μ * window_indicator η l μ := by
  have exists_complex_extension_of_integral := lo_pos_and_le h
  by_cases hw : μ ∈ exists_group_factorization η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (det_scaled_evaluations_eq_smul η) := specialization_eq_lo_mul_exp h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk exists_complex_extension_of_integral.le]
    obtain ⟨on, off⟩ := weight_differences_eq (k := k)    (exists_complex_extension_of_integral.trans hw.1) two
    rw [on, off, hγ, window_indicator_eq_one_of_mem hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [window_indicator_eq_zero_of_not_mem hw] using e μ
    simp [z, complex_expansion_criterion, galois_character_induction, window_indicator_eq_zero_of_not_mem hw]

private theorem wei_123 (h : HomogeneousEliminationData p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * window_indicator η l μ| ≤ η / k * window_indicator η l μ := by
  by_cases hw : μ ∈ exists_group_factorization η l
  · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one]
    have exists_complex_extension_of_integral := lo_pos_and_le h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [specialize_at_vanishing_parameter, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.exists_quartic_decomposition] : (0 : ℝ) ≤ l) h.eta_pos.le)
        (by linarith [h.eta_lt_quarter] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div exists_complex_extension_of_integral).2 hw.1.le, h.eta_pos],
      by linarith [(div_le_iff₀ exists_complex_extension_of_integral).2 up]⟩) hk.le
  · simp [window_indicator_eq_zero_of_not_mem hw]

private def scale_weight (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ)}.indicator (exists_bounded_degree_map η l)
private theorem measurable_bounded_scale_weight (k : ℕ) : measurable_bounded_on_fundamental_interval p (scale_weight η l k) :=
  (measurable_bounded_interval_profile η l).ind_100 (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_bounded_interval_profile (p := p) η l).1)))

private theorem scale_weight_error_bound (h : HomogeneousEliminationData p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (scale_weight η l k μ = 0 ∨ 2 * μ ≤ k * (scale_weight η l k μ : ℝ) ∧ (scale_weight η l k μ : ℝ) ≤ μ) ∧
      |(k * exists_bounded_degree_map η l μ : ℝ) - k * scale_weight η l k μ| ≤ 2 * specialize_at_vanishing_parameter η l * window_indicator η l μ ∧
      |(complex_expansion_criterion k (scale_weight η l k) μ : ℝ) - k * scale_weight η l k μ| ≤ specialize_at_vanishing_parameter η l * window_indicator η l μ ∧
      |(galois_character_induction (scale_weight η l k) μ : ℝ) - 0| ≤ specialize_at_vanishing_parameter η l * window_indicator η l μ := by
  have exists_complex_extension_of_integral := lo_pos_and_le h
  have mul_vec_mem_kernel : 0 ≤ specialize_at_vanishing_parameter η l * window_indicator η l μ := mul_nonneg (by rw [specialization_eq_lo_mul_exp h]; positivity) (by simp)
  have h_mem_1327 : exists_bounded_degree_map η l μ ≠ 0 → μ ∈ exists_group_factorization η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ)}
  by_cases hz : scale_weight η l k μ = 0
  · obtain ⟨on, off⟩ := both_expansions_zero_of_action_zero (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, mul_vec_mem_kernel], by simp [off, mul_vec_mem_kernel]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : exists_bounded_degree_map η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), window_indicator_eq_one_of_mem (h_mem_1327 hp), NNReal.coe_one, mul_one]
    linarith [(h_mem_1327 hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : scale_weight η l k μ = exists_bounded_degree_map η l μ := Set.indicator_of_mem hc _
  have hw := h_mem_1327 (e ▸ hz)
  have mu_ne_zero : 0 < μ := exists_complex_extension_of_integral.trans hw.1
  have hl : specialize_at_vanishing_parameter η l ≤ 2 * lo η l := by simp only [specialize_at_vanishing_parameter, lo]; nlinarith [h.eta_pos, h.eta_lt_quarter, h.exists_quartic_decomposition]
  have le : (exists_bounded_degree_map η l μ : ℝ) ≤ μ := by
    rw [exists_bounded_degree_map, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) mu_ne_zero.le
  obtain ⟨on, off⟩ := weight_differences_eq (k := k) mu_ne_zero (e ▸ hc : 2 * μ ≤ k * (scale_weight η l k μ : ℝ))
  rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos mu_ne_zero]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem window_indicator_lift {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • window_indicator η l) (EquivariantPeriodMap G G' α) := by
  have hb := ((O.exists_successor_lift h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem eliminant_eq_of_fundamental_bounds {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (g : fib_100 p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    exists_bounded_eliminant_of_invariant_family O γ g C s =
      O.Z.F (complex_expansion_criterion C.card γ) (det_linear_evaluations_eq_det_mul_det g s) ⊞₂ O.Z.F (galois_character_induction γ) (det_linear_evaluations_eq_det_mul_det g (exists_conjugate_correspondence s)) :=
  O.Z.finite_modification_weight_formula (linear_independent_reduced_pair g) hγ C e (ne_conjugate_correspondence s)

theorem fiber_mass_of_card_bound {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fiber_difference_values (fun E => c • EquivariantPeriodMap G G' α E) (fun E => c • G.up (j + 1) E) g
    isi_100 (real_place_factor p C x s) ^ 2 = C.card ^ 2 * isi_100 (x s) ^ 2 -
      2 * C.card * α * lo η l * (specialize_at_vanishing_parameter η l - lo η l) + (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (real_place_factor p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • real_place_factor p C x s)
        (fiber_difference_values (EquivariantPeriodMap G G' (α - (C.card : ℝ≥0)⁻¹)) (EquivariantPeriodMap G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / C.card := by
  intro c x
  have exists_complex_extension_of_integral := lo_pos_and_le h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ exists_complex_extension_of_integral.le
  have law := O.exists_computable_theta_level h hG
  have d₀ := coordinate_derivative_ne_zero_1 g s
  have d₁ := coordinate_derivative_ne_zero_1 g (exists_conjugate_correspondence s)
  have ind := projective_conjugate_pair_compatible (linear_independent_reduced_pair g) s
  have hq : O.Lift c (c • α • window_indicator η l) fun E => c • EquivariantPeriodMap G G' α E := by
    simpa using (window_indicator_lift h hG hG' hα).smul h hG c
  set γ := c • α • window_indicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * window_indicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have frame_vanishing_and_independence := indicator_weight_alternative h hα hk eγ
  have hon := expansion_fundamental_interval_bound hq.frame_vanishing_and_independence C.card
  have hoff := character_fundamental_interval_bound hq.frame_vanishing_and_independence
  have has_100 := eliminant_eq_of_fundamental_bounds (O := O) hq.frame_vanishing_and_independence g C (fun μ _ => (frame_vanishing_and_independence μ).1) s
  have combine_nonarchimedean_bounds := quadratic_interval_formula O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(frame_vanishing_and_independence μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [real_place_factor_sq h hG hq, squared_norm_gluing_identity h hG hq, has_100, norm_add_sq_1, O.Z.bilinear_eq_zero_of_linear_independent hon hoff ind, combine_nonarchimedean_bounds,
      quadratic_interval_formula O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(frame_vanishing_and_independence μ).2.1]; ring,
      quadratic_interval_formula O.Z law h d₀ hq.frame_vanishing_and_independence (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [fiber_difference_dist_eq h hG hq, has_100, ← box_zero_eq_top (O.Z.F ((C.card : ℝ≥0) • γ) (det_linear_evaluations_eq_det_mul_det g s)),
      ← map_eq_zero_of_condition O.Z d₁, dist_direct_sum_sq O.Z ind hon hoff (hq.frame_vanishing_and_independence.smul _) measurable_bounded_zero, map_eq_zero_of_condition O.Z d₁,
      ← isi_100, combine_nonarchimedean_bounds, quadratic_interval_expansion O.Z law h d₀ hon (hq.frame_vanishing_and_independence.smul _) 0 (-1) fun μ _ => by
        simp [(frame_vanishing_and_independence μ).2.1, eγ]; ring]
    ring
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1, h.eta_pos]
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η)]
  have com_109 : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' com_109]
    exact shifted_commutator_sandwich_eq_zero
  have dot_product_ad_eq : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos com_109 exists_complex_extension_of_integral).ne'
  have l₀ := window_indicator_lift h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := window_indicator_lift h hG hG' (inv.trans hα)
  obtain ⟨mem, transfer_invariant_valuation_predicate⟩ := fibre_difference_transfer h hG hq g C s
  obtain ⟨mem', h_loc_20146⟩ := fiber_difference_lift_formula h hG l₀ l₁ g s
  have T := exists_rescaled_parameter_bounds O h hG g
  rw [← (fiber_map_dist_and_add h hG O.T ((fiber_closed_box_cone h hG g).1.smul _ _ mem) (fiber_weight_condition_1.mem_fiber_of_mem_restriction mem')).1, O.T.map_nnreal_smul_1,
    ← PrimeLinearModel.transfer_invariant_valuation_predicate, ← PrimeLinearModel.transfer_invariant_valuation_predicate, transfer_invariant_valuation_predicate, h_loc_20146, smul_metric_cone_box _ (exists_bounded_eliminant_of_invariant_family O γ g C s), smul_smul,
    inv_mul_cancel₀ dot_product_ad_eq, has_100, smul_metric_cone_box, ← O.Z.map_smul_of_ne_zero hon _ d₀, ← O.Z.map_smul_of_ne_zero hoff _ d₁,
    T.dist_translate_scaled_sum (T.finite_scale_add (residue_image_mem_fiber O h hG g (hon.smul _) d₀) (residue_image_mem_fiber O h hG g (hoff.smul _) d₁))
      (T.finite_scale_add (residue_image_mem_fiber O h hG g l₀.frame_vanishing_and_independence d₀) (residue_image_mem_fiber O h hG g l₁.frame_vanishing_and_independence d₁))]
  have h_le_3278 : 0 ≤ η / C.card := div_nonneg h.eta_pos.le com_109.le
  have b₀ := dist_le_sqrt_inf_gaps O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.frame_vanishing_and_independence h_le_3278 fun μ _ => by
    refine (wei_123 h com_109 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (frame_vanishing_and_independence μ).2.1]
    field_simp
    ring
  have b₁ := dist_le_sqrt_inf_gaps O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.frame_vanishing_and_independence h_le_3278 fun μ _ => by
    refine (wei_123 h com_109 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (frame_vanishing_and_independence μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) com_109.le)).1 ?_
  rw [dist_direct_sum_sq O.Z ind (hon.smul _) (hoff.smul _) l₀.frame_vanishing_and_independence l₁.frame_vanishing_and_independence]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt wei_121, Real.sq_sqrt (by linarith)]
  ring

theorem fiber_transport_estimate {q : ReductionCompatible W (j + 1)} (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) (g : fib_100 p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := fiber_difference_values q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) g
    dist (real_place_factor p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  intro Φ
  have law := O.exists_computable_theta_level h hG
  have hψ' := measurable_bounded_scale_weight (p := p) (η := η) (l := l) C.card
  have mul_vec_mem_kernel : 0 ≤ specialize_at_vanishing_parameter η l := by rw [specialization_eq_lo_mul_exp h]; exact mul_nonneg (lo_pos_and_le h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (det_linear_evaluations_eq_det_mul_det g v)
  have swap : ∀ v, dist (F (exists_bounded_degree_map η l) v) (F (scale_weight η l C.card) v) ≤ 2 * specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) := fun v =>
    dist_le_sqrt_inf_gaps O.Z law h (coordinate_derivative_ne_zero_1 g v) (hq.frame_vanishing_and_independence.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (scale_weight_error_bound h C.card hμ).2.1
  have exists_bounded_integral_vectors : dist (exists_bounded_eliminant_of_invariant_family O (exists_bounded_degree_map η l) g C s) (exists_bounded_eliminant_of_invariant_family O (scale_weight η l C.card) g C s) ≤
      2 * specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) := by
    refine (dist_place_factor_le_sum C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (det_scaled_evaluations_eq_smul η)]
    have com_109 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ com_109.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.map_smul_of_ne_zero hq.frame_vanishing_and_independence _ (coordinate_derivative_ne_zero_1 g v), O.Z.map_smul_of_ne_zero hψ' _ (coordinate_derivative_ne_zero_1 g v),
      MetricCone.dist_smul_smul] at this
    rw [le_div_iff₀' com_109]; exact_mod_cast this
  have han : dist (exists_bounded_eliminant_of_invariant_family O (scale_weight η l C.card) g C s) (F (scale_weight η l C.card) s) ≤
      specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) + specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) := by
    rw [eliminant_eq_of_fundamental_bounds hψ' g C (fun μ hμ => (scale_weight_error_bound h C.card hμ).1) s, ← box_zero_eq_top (F _ s),
      ← map_eq_zero_of_condition O.Z (coordinate_derivative_ne_zero_1 g (exists_conjugate_correspondence s))]
    refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine dist_le_sqrt_inf_gaps O.Z law h (coordinate_derivative_ne_zero_1 g _) ?_ ?_ mul_vec_mem_kernel fun μ hμ => ?_
    exacts [expansion_fundamental_interval_bound hψ' _, hψ'.smul _, by simpa using (scale_weight_error_bound h C.card hμ).2.2.1,
      character_fundamental_interval_bound hψ', measurable_bounded_zero, (scale_weight_error_bound h C.card hμ).2.2.2]
  have log_height_ratio_le : 6 * specialize_at_vanishing_parameter η l ≤ 7 * l := by rw [specialize_at_vanishing_parameter]; nlinarith [h.exists_quartic_decomposition, h.eta_lt_quarter]
  rw [fiber_difference_dist_eq h hG hq]
  refine (dist_triangle4 _ _ (F (scale_weight η l C.card) s) _).trans
    ((add_le_add_three exists_bounded_integral_vectors han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right log_height_ratio_le (Real.sqrt_nonneg (det_scaled_evaluations_eq_smul η))]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights

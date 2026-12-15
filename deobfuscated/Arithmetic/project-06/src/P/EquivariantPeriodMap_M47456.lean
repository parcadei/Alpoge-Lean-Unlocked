module

public import P.ExistsBoundedEliminantOfInvariantFamil_M52519
public import P.LoPosAndLe_M83176

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

abbrev EquivariantPeriodMap (G : ReductionCompatible W j) (G' : ReductionCompatible W (j + 1)) (α : ℝ≥0) : ReductionCompatible W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem indicator_weight_alternative (h : HomogeneousEliminationData p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * window_indicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (complex_expansion_criterion k γ μ : ℝ) = (k * α * lo η l - μ) * window_indicator η l μ ∧ (galois_character_induction γ μ : ℝ) = μ * window_indicator η l μ := by
  have exists_complex_extension_of_integral := lo_pos_and_le h
  by_cases hw : μ ∈ exists_group_factorization η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [window_indicator_eq_one_of_mem hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk exists_complex_extension_of_integral.le
      have := hw.2.trans_eq (specialization_eq_lo_mul_exp h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := weight_differences_eq (exists_complex_extension_of_integral.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right exists_complex_extension_of_integral.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, window_indicator_eq_one_of_mem hw, NNReal.coe_one]
      ring
    · rw [b, window_indicator_eq_one_of_mem hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [window_indicator_eq_zero_of_not_mem hw] using e μ
    simp [e₀, both_expansions_zero_of_action_zero (k     := k) e₀, window_indicator_eq_zero_of_not_mem hw]

private theorem wei_123 (h : HomogeneousEliminationData p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * window_indicator η l μ| ≤ η / k * window_indicator η l μ := by
  by_cases hw : μ ∈ exists_group_factorization η l
  · have exists_complex_extension_of_integral := lo_pos_and_le h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (specialization_eq_lo_mul_exp h)).le.trans (by gcongr; exact h.abs_entry_list_prod_le.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) exists_complex_extension_of_integral.le) hk.le)]
    gcongr
    rw [div_le_iff₀ exists_complex_extension_of_integral]
    linarith
  · simp [window_indicator_eq_zero_of_not_mem hw]

private def scale_weight (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ)}.indicator (exists_bounded_degree_map η l)
private theorem measurable_bounded_scale_weight (k : ℕ) : measurable_bounded_on_fundamental_interval p (scale_weight η l k) := (measurable_bounded_interval_profile η l).ind_100 (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (measurable_bounded_interval_profile (p := p) η l).1).const_mul _))
private theorem scale_weight_error_bound (h : HomogeneousEliminationData p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (scale_weight η l k μ = 0 ∨ 2 * μ ≤ k * (scale_weight η l k μ : ℝ) ∧ (scale_weight η l k μ : ℝ) ≤ μ) ∧
      |(k * exists_bounded_degree_map η l μ : ℝ) - k * scale_weight η l k μ| ≤ 2 * specialize_at_vanishing_parameter η l * window_indicator η l μ ∧
      |(complex_expansion_criterion k (scale_weight η l k) μ : ℝ) - k * scale_weight η l k μ| ≤ specialize_at_vanishing_parameter η l * window_indicator η l μ ∧
      |(galois_character_induction (scale_weight η l k) μ : ℝ) - 0| ≤ specialize_at_vanishing_parameter η l * window_indicator η l μ := by
  have mu_ne_zero : 0 < μ := zero_lt_one.trans_le hμ.1
  have mul_vec_mem_kernel : 0 ≤ specialize_at_vanishing_parameter η l := mul_nonneg (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_pos])
  obtain ⟨small, supp⟩ := h.degree_bound_le_smul_window μ
  by_cases exi_138 : 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ)
  · have e : scale_weight η l k μ = exists_bounded_degree_map η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ)}) exi_138 _
    have hw : μ ∈ exists_group_factorization η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at exi_138; simp at exi_138; linarith)
    obtain ⟨a, b⟩ := weight_differences_eq (γ := scale_weight η l k) mu_ne_zero (e ▸ exi_138)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.exists_square_decomposition_of_quartic, h.eta_pos, h.eta_lt_quarter]
    rw [a, b, e, window_indicator_eq_one_of_mem hw]
    refine ⟨.inr ⟨exi_138, small.trans (low.trans hw.1.le)⟩, by simpa using mul_vec_mem_kernel, ?_, ?_⟩ <;>
      simpa [abs_of_pos mu_ne_zero] using hw.2.le
  · have e : scale_weight η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (exists_bounded_degree_map η l μ : ℝ)}) exi_138 _
    obtain ⟨a, b⟩ := both_expansions_zero_of_action_zero (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg mul_vec_mem_kernel (NNReal.coe_nonneg _),
      by simpa using mul_nonneg mul_vec_mem_kernel (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ exists_group_factorization η l
    · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 exi_138]
    · simp [window_indicator_eq_zero_of_not_mem hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem window_indicator_lift {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • window_indicator η l) (EquivariantPeriodMap G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.exists_successor_lift h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem eliminant_eq_of_fundamental_bounds {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    exists_bounded_eliminant_of_invariant_family O γ g C s = O.Z.F (complex_expansion_criterion C.card γ) (det_linear_evaluations_eq_det_mul_det g s) ⊞₂ O.Z.F (galois_character_induction γ) (det_linear_evaluations_eq_det_mul_det g (exists_conjugate_correspondence s)) :=
  O.Z.finite_modification_weight_formula (linear_independent_reduced_pair g) hγ C e (ne_conjugate_correspondence s)

theorem fiber_mass_of_card_bound {G' : ReductionCompatible W (j + 1)} (hG' : O.Lift 1 (window_indicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : fib_100 p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fiber_difference_values (fun E => c • EquivariantPeriodMap G G' α E) (fun E => c • G.up (j + 1) E) g
    isi_100 (real_place_factor p C x s) ^ 2 = C.card ^ 2 * isi_100 (x s) ^ 2 - 2 * C.card * α * lo η l * (specialize_at_vanishing_parameter η l - lo η l) +
      (specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2) ∧
    dist (real_place_factor p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = specialize_at_vanishing_parameter η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • real_place_factor p C x s) (fiber_difference_values (EquivariantPeriodMap G G' (α - (C.card : ℝ≥0)⁻¹)) (EquivariantPeriodMap G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / C.card := by
  intro c x
  have exists_complex_extension_of_integral := lo_pos_and_le h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ exists_complex_extension_of_integral.le
  have hq : O.Lift c (c • α • window_indicator η l) fun E => c • EquivariantPeriodMap G G' α E := by
    simpa using (window_indicator_lift h hG hG' hα).smul h hG c
  set γ := c • α • window_indicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * window_indicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have frame_vanishing_and_independence := indicator_weight_alternative h hα hk eγ
  have has_100 := eliminant_eq_of_fundamental_bounds (O := O) hq.frame_vanishing_and_independence g C (fun μ _ => (frame_vanishing_and_independence μ).1) s
  have law := O.exists_computable_theta_level h hG
  have d₀ := coordinate_derivative_ne_zero_1 g s
  have d₁ := coordinate_derivative_ne_zero_1 g (exists_conjugate_correspondence s)
  have ind := projective_conjugate_pair_compatible (linear_independent_reduced_pair g) s
  have on := expansion_fundamental_interval_bound hq.frame_vanishing_and_independence C.card
  have off := character_fundamental_interval_bound hq.frame_vanishing_and_independence
  have h_loc_13182 := quadratic_interval_formula O.Z law h d₁ off 0 1 fun μ _ => by rw [(frame_vanishing_and_independence μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [real_place_factor_sq h hG hq, squared_norm_gluing_identity h hG hq, has_100, norm_add_sq_1, O.Z.bilinear_eq_zero_of_linear_independent on off ind, h_loc_13182,
      quadratic_interval_formula O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(frame_vanishing_and_independence μ).2.1]; ring,
      quadratic_interval_formula O.Z law h d₀ hq.frame_vanishing_and_independence (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [fiber_difference_dist_eq h hG hq, has_100, ← box_zero_eq_top (O.Z.F (_ • γ) _), ← map_eq_zero_of_condition O.Z d₁,
      dist_direct_sum_sq O.Z ind on off (hq.frame_vanishing_and_independence.smul _) measurable_bounded_zero, map_eq_zero_of_condition O.Z d₁, ← isi_100, h_loc_13182,
      quadratic_interval_expansion O.Z law h d₀ on (hq.frame_vanishing_and_independence.smul _) 0 (-1) fun μ _ => by simp [(frame_vanishing_and_independence μ).2.1, eγ]; ring]
    ring
  have mem_level_three_of_related : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η), h.abs_entry_list_prod_le.1, h.eta_pos]) hk
  have mul_106 : (2 : ℝ) ≤ C.card := mem_level_three_of_related.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have com_109 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' com_109]
    linarith
  have dot_product_ad_eq : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos com_109 exists_complex_extension_of_integral).ne'
  have l₀ := window_indicator_lift h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := window_indicator_lift h hG hG' (inv.trans hα)
  obtain ⟨mem, transfer_invariant_valuation_predicate⟩ := fibre_difference_transfer h hG hq g C s
  obtain ⟨mem', h_loc_20146⟩ := fiber_difference_lift_formula h hG l₀ l₁ g s
  have T := exists_rescaled_parameter_bounds O h hG g
  rw [← (fiber_map_dist_and_add h hG O.T ((fiber_closed_box_cone h hG g).1.smul _ _ mem) (fiber_weight_condition_1.mem_fiber_of_mem_restriction mem')).1, O.T.map_nnreal_smul_1, ← PrimeLinearModel.transfer_invariant_valuation_predicate, ← PrimeLinearModel.transfer_invariant_valuation_predicate,
    transfer_invariant_valuation_predicate, h_loc_20146, smul_metric_cone_box _ (exists_bounded_eliminant_of_invariant_family O γ g C s), smul_smul, inv_mul_cancel₀ dot_product_ad_eq, has_100, smul_metric_cone_box, ← O.Z.map_smul_of_ne_zero on _ d₀,
    ← O.Z.map_smul_of_ne_zero off _ d₁,
    T.dist_translate_scaled_sum (T.finite_scale_add (residue_image_mem_fiber O h hG g (on.smul _) d₀) (residue_image_mem_fiber O h hG g (off.smul _) d₁))
      (T.finite_scale_add (residue_image_mem_fiber O h hG g l₀.frame_vanishing_and_independence d₀) (residue_image_mem_fiber O h hG g l₁.frame_vanishing_and_independence d₁))]
  have eta_pos : 0 ≤ η / C.card := div_nonneg h.eta_pos.le com_109.le
  have b₀ := dist_le_sqrt_inf_gaps O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.frame_vanishing_and_independence eta_pos fun μ _ => by
    refine (wei_123 h com_109 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (frame_vanishing_and_independence μ).2.1]
    field_simp
    ring
  have b₁ := dist_le_sqrt_inf_gaps O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.frame_vanishing_and_independence eta_pos fun μ _ => by
    refine (wei_123 h com_109 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (frame_vanishing_and_independence μ).2.2]
    ring
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1, h.eta_pos]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) com_109.le)).1 ?_
  rw [dist_direct_sum_sq O.Z ind (on.smul _) (off.smul _) l₀.frame_vanishing_and_independence l₁.frame_vanishing_and_independence]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt wei_121, Real.sq_sqrt (by linarith)]
  ring

theorem fiber_transport_estimate {q : ReductionCompatible W (j + 1)} (hq : O.Lift (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) q) (g : fib_100 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := fiber_difference_values q (fun E => RationalSymplecticTransport η l • G.up (j + 1) E) g
    dist (real_place_factor p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  intro Φ
  have law := O.exists_computable_theta_level h hG
  have ψ' := measurable_bounded_scale_weight (p := p) (η := η) (l := l) C.card
  have mul_vec_mem_kernel : 0 ≤ specialize_at_vanishing_parameter η l := mul_nonneg (by linarith [h.exists_square_decomposition_of_quartic]) (by linarith [h.eta_pos])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • exists_bounded_degree_map η l) (det_linear_evaluations_eq_det_mul_det g v))
      (O.Z.F ((C.card : ℝ≥0) • scale_weight η l C.card) (det_linear_evaluations_eq_det_mul_det g v)) ≤ 2 * specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) := fun v => dist_le_sqrt_inf_gaps O.Z law h (coordinate_derivative_ne_zero_1 g v) (hq.frame_vanishing_and_independence.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (scale_weight_error_bound h C.card hμ).2.1
  have exists_bounded_integral_vectors : dist (exists_bounded_eliminant_of_invariant_family O (exists_bounded_degree_map η l) g C s) (exists_bounded_eliminant_of_invariant_family O (scale_weight η l C.card) g C s) ≤ 2 * specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (dist_place_factor_le_sum _ s).trans (by rw [Finset.sum_empty]; positivity)
    have com_109 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (dist_place_factor_le_sum C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.map_smul_of_ne_zero hq.frame_vanishing_and_independence _ (coordinate_derivative_ne_zero_1 g v), O.Z.map_smul_of_ne_zero ψ' _ (coordinate_derivative_ne_zero_1 g v), MetricCone.dist_smul_smul] at this
      rwa [le_div_iff₀' com_109]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ com_109.ne']
  have han : dist (exists_bounded_eliminant_of_invariant_family O (scale_weight η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • scale_weight η l C.card) (det_linear_evaluations_eq_det_mul_det g s)) ≤
      specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) + specialize_at_vanishing_parameter η l * √(det_scaled_evaluations_eq_smul η) := by
    rw [eliminant_eq_of_fundamental_bounds ψ' g C fun μ hμ => (scale_weight_error_bound h C.card hμ).1, ← box_zero_eq_top (O.Z.F (_ • _) _),
      ← map_eq_zero_of_condition O.Z (coordinate_derivative_ne_zero_1 g (exists_conjugate_correspondence s))]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add
      (dist_le_sqrt_inf_gaps O.Z law h (coordinate_derivative_ne_zero_1 g s) (expansion_fundamental_interval_bound ψ' _) (ψ'.smul _) mul_vec_mem_kernel fun μ hμ => by
        simpa using (scale_weight_error_bound h C.card hμ).2.2.1)
      (dist_le_sqrt_inf_gaps O.Z law h (coordinate_derivative_ne_zero_1 g _) (character_fundamental_interval_bound ψ') measurable_bounded_zero mul_vec_mem_kernel fun μ hμ =>
        (scale_weight_error_bound h C.card hμ).2.2.2))
  have log_height_ratio_le : 6 * specialize_at_vanishing_parameter η l ≤ 7 * l := by rw [specialize_at_vanishing_parameter]; nlinarith [h.exists_square_decomposition_of_quartic, h.eta_lt_quarter]
  rw [fiber_difference_dist_eq h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three exists_bounded_integral_vectors han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right log_height_ratio_le (Real.sqrt_nonneg (det_scaled_evaluations_eq_smul η))]

end Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights

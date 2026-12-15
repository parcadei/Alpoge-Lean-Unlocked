module
public import P.HasDerivAtChartAffineLine_M72355
import all P.DistTranslateScaledSum_M08575
import all P.EquivariantPeriodMap_M47456

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueArithmetic
open MetricCone Had_100 PrimeLocalAnalysis IntegrablePrimeWeights
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} [W.IsDense]
  {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : ReductionCompatible W (j + 1)}

abbrev residue_coordinate_1 (p j : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0)
abbrev split_variable_equiv (p j : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1)

theorem projective_combination_zero (X Y : characteristic_locus → ZMod (p ^ (j + 1))) : projective_linear_combination X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [projective_linear_combination]
theorem linear_combination_one (X Y : characteristic_locus → ZMod (p ^ (j + 1))) :
    projective_linear_combination X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [projective_linear_combination, ZMod.val_one]
theorem reduce_finsupp_one_point : deriv_adjoint_exponential j ((0 : ZMod p) : OnePoint (ZMod p)) = reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) := by simp [deriv_adjoint_exponential, IntegrablePrimeWeights.det_linear_evaluations_eq_det_mul_det, projective_linear_combination_1]

include h hG
theorem lift_at_projective_point (hq : O.Lift c γ q) {s : OnePoint (padic_matrix_set_transform p)} (hs : s ∉ projective_residue_finset p ∨ ∃ t, exists_intermediate_field_with_indep_generators p t = s) :
    let z := theta_triple_profile (q (residue_coordinate_1 p j)) (q (fun ω => residue_coordinate_1 p j ω + split_variable_equiv p j ω) ⊞₂ c • G.up (j + 1) (split_variable_equiv p j)) (q (split_variable_equiv p j))
    finite_point_modification p (projective_residue_finset p) z s ∈ local_model_submodule_2 G 1 ∧ O.transfer_invariant_valuation_predicate (finite_point_modification p (projective_residue_finset p) z s) = prime_model_filtration O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := fiber_difference_diagonal_bound h hG hq (g := 1) rfl (1 : ZMod p)
  rw [fiber_difference_values, scaled_pair_sum, linear_combination_one] at mid
  exact has_100 h hG hq.frame_vanishing_and_independence rfl (reduce_finsupp_one_point (p := p) ▸ even_coordinate_left_bound h hG hq 1) mid (even_coordinate_right_bound h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem residue_frame_reduction (hq : O.Lift c γ q) {s : OnePoint (padic_matrix_set_transform p)} (hs : s ∉ projective_residue_finset p ∨ ∃ t, exists_intermediate_field_with_indep_generators p t = s) :
    let z := theta_triple_profile (q (residue_coordinate_1 p j) ⊞₂ c • G.up (j + 1) (split_variable_equiv p j)) (q fun ω => residue_coordinate_1 p j ω + split_variable_equiv p j ω) (q (split_variable_equiv p j))
    finite_point_modification p (projective_residue_finset p) z s ∈ local_model_submodule_2 G 1 ∧ O.transfer_invariant_valuation_predicate (finite_point_modification p (projective_residue_finset p) z s) = prime_model_filtration O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := comparison_generators_eq (1 : fib_100 p j) (1 : ZMod p)
  have mid := fiber_difference_diagonal_bound h hG hq (g := g) f.span (0 : ZMod p)
  have fst := even_coordinate_left_bound h hG hq g
  have snd := even_coordinate_right_bound h hG hq g
  rw [fiber_difference_values, scaled_pair_sum, projective_combination_zero] at mid
  rw [f.line, f.reduce_first_eq, linear_combination_one] at fst
  rw [f.even_form_second_eq, f.reduce_second_eq] at snd
  exact has_100 h hG hq.frame_vanishing_and_independence f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem lift_residue_action (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (residue_coordinate_1 p j) ⊞₂ q (split_variable_equiv p j)) ⊞₂ fiber_difference_values q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ local_model_submodule_2 G 1 ∧
      O.transfer_invariant_valuation_predicate u = O.Z.F (γ + γ) (deriv_adjoint_exponential j s) ⊞₂ O.Z.F γ (deriv_adjoint_exponential j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : fiber_difference_values q q 1 (s : OnePoint (ZMod p)) = q (residue_coordinate_1 p j) ⊞₂ q (split_variable_equiv p j) := by
    simpa only [nsmul_eq_mul, fiber_difference_values, scaled_pair_sum, projective_linear_combination, projective_cases] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).local_data_add_nsmul hq.equivariant_filtration_assignment_of_approx.eqv hq.equivariant_filtration_assignment_of_approx.eqv s.val (uniformization_even_coordinate_pair 1)
  obtain ⟨mem, transfer_invariant_valuation_predicate⟩ := fiber_difference_lift_formula h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', h_loc_20146⟩ := lift_fiber_transfer_formula h hG hq 1 (s : OnePoint (ZMod p))
  have ind := projective_conjugate_pair_compatible (linear_independent_reduced_pair (1 : fib_100 p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.tensor_subspace_of_ne_zero h hG 1 hq.frame_vanishing_and_independence d₀
  have nonempty_fundamental_interval_measure := (dist_add_le_on_compact (indicator_transform_range O.Z d₀) (indicator_transform_range O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.bilinear_eq_zero_of_linear_independent ha hb ind)
    ⟨γ, hq.frame_vanishing_and_independence, rfl⟩ ⟨γ, hq.frame_vanishing_and_independence, rfl⟩ ⟨γ, hq.frame_vanishing_and_independence, rfl⟩ (indicator_transform_range O.Z d₁).zero).2.2
  have prod := (O.tensor_subspace_pairing_expansion h hG ((O.tensor_subspace_box_cone h hG 1).box _ F₀ _ (O.tensor_subspace_of_ne_zero h hG 1 hq.frame_vanishing_and_independence d₁)) F₀ c c c c).2
  rw [box_zero_eq_top, box_zero_eq_top, ← O.Z.configuration_add_eq_union hq.frame_vanishing_and_independence hq.frame_vanishing_and_independence d₀] at nonempty_fundamental_interval_measure
  rw [← smul_metric_cone_box, smul_add_smul_same] at prod
  rw [← flat]
  refine ⟨fiber_weight_condition_1.mem_fiber_of_mem_restriction (mem.box h hG mem'), ?_⟩
  rw [O.transfer_add_1 h hG (fiber_weight_condition_1.mem_fiber_of_mem_restriction mem) (fiber_weight_condition_1.mem_fiber_of_mem_restriction mem'), transfer_invariant_valuation_predicate, h_loc_20146, binary_sum_comm _ (c • V' O 1), binary_sum_comm _ (c • V' O 1)]
  exact prod.trans ((binary_sum_comm _ _).trans (congrArg (· ⊞₂ _) nonempty_fundamental_interval_measure))

theorem profile_difference_bound (s : ZMod p) :
    let γ := (lo η l).toNNReal • window_indicator η l
    dist (exists_bounded_eliminant_of_invariant_family O γ 1 (projective_residue_points p) s) (O.Z.F (γ + γ) (deriv_adjoint_exponential j s) ⊞₂ O.Z.F γ (deriv_adjoint_exponential j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  intro γ
  have hγ : measurable_bounded_on_fundamental_interval p γ := (window_indicator_measurable_bounded_1 η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * window_indicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos_and_le h).le]
  have three : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ (projective_residue_points p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [card_projective_residue_points]
    push_cast
    linarith [h.abs_entry_list_prod_le.2.2, h.eta_lt_quarter]
  have frame_vanishing_and_independence := indicator_weight_alternative h le_rfl three eγ
  have ind := projective_conjugate_pair_compatible (linear_independent_reduced_pair (1 : fib_100 p j)) (s : OnePoint (ZMod p))
  have on := expansion_fundamental_interval_bound hγ (projective_residue_points p).card
  have off := character_fundamental_interval_bound hγ
  have size : 0 ≤ η * l := mul_nonneg h.eta_pos.le (by linarith [h.exists_square_decomposition_of_quartic])
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1, h.eta_pos]
  have mab_100 : ∀ μ, |(μ - lo η l) * window_indicator η l μ| ≤ η * l * window_indicator η l μ := fun μ => by
    by_cases hw : μ ∈ exists_group_factorization η l
    · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [specialize_at_vanishing_parameter] at this
      rw [lo]
      linarith
    · simp [window_indicator_eq_zero_of_not_mem hw]
  have b₀ := dist_le_sqrt_inf_gaps O.Z (O.exists_computable_theta_level h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (mab_100 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(frame_vanishing_and_independence μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, card_projective_residue_points]
    push_cast
    ring
  have b₁ := dist_le_sqrt_inf_gaps O.Z (O.exists_computable_theta_level h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (mab_100 μ).trans_eq' (congrArg _ ?_)
    rw [(frame_vanishing_and_independence μ).2.2, eγ]
    push_cast
    ring
  rw [eliminant_eq_of_fundamental_bounds hγ 1 _ (fun μ _ => (frame_vanishing_and_independence μ).1)]
  refine (dist_direct_sum_sq O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt wei_121]
  ring

theorem compatible_reduction_succ (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • window_indicator η l) q) (s : ZMod p) :
    let y : ReductionCompatible W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (finite_point_modification p (projective_residue_finset p) (theta_triple_profile (q (residue_coordinate_1 p j)) (q (fun ω => residue_coordinate_1 p j ω + split_variable_equiv p j ω) ⊞₂ y (split_variable_equiv p j)) (q (split_variable_equiv p j)))
      (exists_intermediate_field_with_indep_generators p s)) ((q (residue_coordinate_1 p j) ⊞₂ q (split_variable_equiv p j)) ⊞₂ fiber_difference_values q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  obtain ⟨mem, transfer_invariant_valuation_predicate⟩ := lift_at_projective_point h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', h_loc_20146⟩ := lift_residue_action h hG hq s
  have T := exists_rescaled_parameter_bounds O h hG 1
  intro y
  rw [← O.orthogonal_distance_preservation h hG mem mem', transfer_invariant_valuation_predicate, h_loc_20146, eliminant_fixed_representative, T.dist_translate_scaled_sum (eliminant_mem_reindexed_fiber h hG hq.frame_vanishing_and_independence 1 _ _)
    (T.finite_scale_add (residue_image_mem_fiber O h hG 1 (hq.frame_vanishing_and_independence.add hq.frame_vanishing_and_independence) (coordinate_derivative_ne_zero_1 _ _)) (residue_image_mem_fiber O h hG 1 hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 _ _)))]
  exact profile_difference_bound h hG s

end Ari_102.Pri_101.PrimeResidueArithmetic

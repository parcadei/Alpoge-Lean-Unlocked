module
public import P.HasDerivAtChartAffineLine_M80645
import all P.DistTranslateScaledSum_M24241
import all P.EquivariantPeriodMap_M20239

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueArithmetic
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis IntegrablePrimeWeights
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}
  [W.IsDense] {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : ReductionCompatible W (j + 1)}

abbrev residue_coordinate_1 (p j : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0)
abbrev split_variable_equiv (p j : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) := even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1)

theorem projective_combination_zero (X Y : characteristic_locus → ZMod (p ^ (j + 1))) :
    projective_linear_combination X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [projective_linear_combination]

theorem linear_combination_one (X Y : characteristic_locus → ZMod (p ^ (j + 1))) :
    projective_linear_combination X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [projective_linear_combination, ZMod.val_one]

theorem reduce_finsupp_one_point : deriv_adjoint_exponential j ((0 : ZMod p) : OnePoint (ZMod p)) = reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) := by
  show reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) + (0 : ZMod p) • reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem lift_at_projective_point (hq : O.Lift c γ q) {s : OnePoint (padic_matrix_set_transform p)} (hs : s ∉ projective_residue_finset p ∨ ∃ t, exists_intermediate_field_with_indep_generators p t = s) :
    let z := theta_triple_profile (q (residue_coordinate_1 p j)) (q (fun ω => residue_coordinate_1 p j ω + split_variable_equiv p j ω) ⊞₂ c • G.up (j + 1) (split_variable_equiv p j))
      (q (split_variable_equiv p j))
    finite_point_modification p (projective_residue_finset p) z s ∈ local_model_submodule_2 G 1 ∧
      O.transfer_invariant_valuation_predicate (finite_point_modification p (projective_residue_finset p) z s) = prime_model_filtration O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : GaloisEquivariantPlaneData (1 : fib_100 p j) := rfl
  have h₀ := even_coordinate_left_bound h hG hq 1
  rw [← reduce_finsupp_one_point] at h₀
  have h₁ := fiber_difference_diagonal_bound h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [fiber_difference_values, scaled_pair_sum, linear_combination_one] at h₁
  exact has_100 h hG hq.frame_vanishing_and_independence hP h₀ h₁ (even_coordinate_right_bound h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem residue_frame_reduction (hq : O.Lift c γ q) {s : OnePoint (padic_matrix_set_transform p)} (hs : s ∉ projective_residue_finset p ∨ ∃ t, exists_intermediate_field_with_indep_generators p t = s) :
    let z := theta_triple_profile (q (residue_coordinate_1 p j) ⊞₂ c • G.up (j + 1) (split_variable_equiv p j)) (q fun ω => residue_coordinate_1 p j ω + split_variable_equiv p j ω)
      (q (split_variable_equiv p j))
    finite_point_modification p (projective_residue_finset p) z s ∈ local_model_submodule_2 G 1 ∧
      O.transfer_invariant_valuation_predicate (finite_point_modification p (projective_residue_finset p) z s) = prime_model_filtration O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := comparison_generators_eq (1 : fib_100 p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := fiber_difference_diagonal_bound h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [fiber_difference_values, scaled_pair_sum, projective_combination_zero] at h₀
  have h₁ := even_coordinate_left_bound h hG hq g
  rw [b₀, e₀, linear_combination_one] at h₁
  have h₂ := even_coordinate_right_bound h hG hq g
  rw [b₁, e₁] at h₂
  exact has_100 h hG hq.frame_vanishing_and_independence hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem lift_residue_action (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (residue_coordinate_1 p j) ⊞₂ q (split_variable_equiv p j)) ⊞₂ fiber_difference_values q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ local_model_submodule_2 G 1 ∧
      O.transfer_invariant_valuation_predicate u = O.Z.F (γ + γ) (deriv_adjoint_exponential j s) ⊞₂ O.Z.F γ (deriv_adjoint_exponential j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨h_loc_24651, h_loc_7414, ind⟩ := uniform_pair_iff.1 (uniformization_projective_transform (uniformization_even_coordinate_pair (1 : fib_100 p j))
    (s : OnePoint (ZMod p))).1
  have combine_polynomial_atlases := O.lift_smul_up h hG c
  have hlo_172 := hq.box h hG hq
  have shift := Le.local_data_add_nsmul hq.equivariant_filtration_assignment_of_approx.eqv hq.equivariant_filtration_assignment_of_approx.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (uniformization_even_coordinate_pair 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (polar_cone_of_indep ind (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_24651) (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_24651) (hlo_172.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_24651)
    (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_7414) (combine_polynomial_atlases.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_7414)).2.2
  have e : u = fiber_difference_values (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (residue_coordinate_1 p j) ⊞₂ q (split_variable_equiv p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := fiber_difference_lift_formula h hG hlo_172 (hq.box h hG combine_polynomial_atlases) 1 s
  rw [e, hgr, add_zero]
  exact ⟨PrimeIndexedMeasures.mem_fiber_of_witness hu, rfl⟩

theorem profile_difference_bound (s : ZMod p) :
    let γ := (lo η l).toNNReal • window_indicator η l
    dist (exists_bounded_eliminant_of_invariant_family O γ 1 (projective_residue_points p) s) (O.Z.F (γ + γ) (deriv_adjoint_exponential j s) ⊞₂ O.Z.F γ (deriv_adjoint_exponential j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  intro γ
  have eta_pos := h.eta_pos
  have eta_lt_quarter := h.eta_lt_quarter
  have exists_square_decomposition_of_quartic := h.exists_quartic_decomposition
  have hγ : measurable_bounded_on_fundamental_interval p γ := (window_indicator_measurable_bounded_1 η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ ((projective_residue_points p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [card_projective_residue_points, det_scaled_evaluations_eq_smul, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * window_indicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos_and_le h).le]
  have pa := fun μ => indicator_weight_alternative h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → measurable_bounded_on_fundamental_interval p a → measurable_bounded_on_fundamental_interval p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (window_indicator η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := fun hd ha ha' eq => by
    have b := dist_le_sqrt_inf_gaps O.Z (O.exists_computable_theta_level h hG) h hd ha ha' (c := η * l)
      (mul_pos eta_pos (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ exists_group_factorization η l
      · rw [window_indicator_eq_one_of_mem hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos eta_pos (by linarith : (0 : ℝ) < l),
          show specialize_at_vanishing_parameter η l - lo η l = 3 * η * l / 4 by simp only [specialize_at_vanishing_parameter, lo]; ring]
      · simp [window_indicator_eq_zero_of_not_mem hw]
    simpa [mul_pow, Real.sq_sqrt wei_121] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := projective_conjugate_pair_compatible (linear_independent_reduced_pair (1 : fib_100 p j)) (s : OnePoint (ZMod p))
  rw [eliminant_eq_of_fundamental_bounds (O := O) hγ 1 (projective_residue_points p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have energy_gap_le_perturbed_norm_sq := dist_direct_sum_sq O.Z hd (expansion_fundamental_interval_bound hγ (projective_residue_points p).card) (character_fundamental_interval_bound hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq energy_gap_le_perturbed_norm_sq).trans
    ((add_le_add (bound (hd.ne_zero 0) (expansion_fundamental_interval_bound hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (character_fundamental_interval_bound hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, card_projective_residue_points, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem compatible_reduction_succ (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • window_indicator η l) q) (s : ZMod p) :
    let y : ReductionCompatible W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (finite_point_modification p (projective_residue_finset p)
        (theta_triple_profile (q (residue_coordinate_1 p j)) (q (fun ω => residue_coordinate_1 p j ω + split_variable_equiv p j ω) ⊞₂ y (split_variable_equiv p j)) (q (split_variable_equiv p j))) (exists_intermediate_field_with_indep_generators p s))
      ((q (residue_coordinate_1 p j) ⊞₂ q (split_variable_equiv p j)) ⊞₂ fiber_difference_values q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  intro y
  have hγ : measurable_bounded_on_fundamental_interval p ((lo η l).toNNReal • window_indicator η l) := (window_indicator_measurable_bounded_1 η l).smul _
  obtain ⟨m₁, g₁⟩ := lift_at_projective_point h hG hq (s := exists_intermediate_field_with_indep_generators p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := lift_residue_action h hG hq s
  rw [← O.orthogonal_distance_preservation h hG m₁ m₂, g₁, g₂, eliminant_fixed_representative]
  have T := IntegrablePrimeWeights.exists_rescaled_parameter_bounds O h hG 1
  rw [T.dist_translate_scaled_sum (eliminant_mem_reindexed_fiber (O := O) h hG hγ 1 (projective_residue_points p) s) (T.finite_scale_add
    (residue_image_mem_fiber O h hG 1 (hγ.add hγ) (coordinate_derivative_ne_zero_1 1 (s : OnePoint (ZMod p))))
    (residue_image_mem_fiber O h hG 1 hγ (coordinate_derivative_ne_zero_1 1 OnePoint.infty)))]
  exact profile_difference_bound h hG s

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueArithmetic

module

public import P.PairingAddOfComplementary_M62245
import P.FinsetSumCharacterCongr_M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeLinearIndependence_1
variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {Γ : Type} [Group Γ] (a : AdmissibleSubobjectAction Γ M) (g : Γ)

theorem map_preserves_bilinear_form (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y

theorem cone_map_pair : ClosedPairedBoxCone {x : M.F × M.F | a.adjoint_sub_eq_smul_imaginary_unit g x.1 = x.2} where
  zero := cone_map_zero _ _
  smul := by
    rintro c x _ (rfl : a.adjoint_sub_eq_smul_imaginary_unit g x = _)
    exact map_cone_smul _ _ c x
  box := by
    rintro x _ y _ (rfl : a.adjoint_sub_eq_smul_imaginary_unit g x = _) (rfl : a.adjoint_sub_eq_smul_imaginary_unit g y = _)
    exact map_binary_sum _ _ x y
  closed := isClosed_eq ((induced_map_isometry (a.hom g) (a.eta_100 g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((measure_hom_of_singleton_bounds p _ _ _ (a.hom g) (a.eta_100 g Unit)).symm.trans (finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 wed_100
    rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v]
    exact hz v hv'

end PrimeLinearIndependence_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearModel
variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
open PrimeLinearIndependence_1
include h hG

theorem adjoint_fiber_action (g : fib_100 p j) {c : residue_linear_subgroup p} (hc : ∀ a, c.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, projective_reduction_family G (Submodule.span (ZMod p) {c.1 d}) n =
      (fiber_subobject_action W j).adjoint_sub_eq_smul_imaginary_unit g (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [finitary_linear_group.eventually_finitary_condition g, eventually_span_singleton_le_bound d] with n hn hB
    rw [fiber_action_eq_lie_smul, smul_projective_reduction_family h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.direction_eq_low_span d hd, O.direction_eq_low_span _ (by simpa using hd), O.T.map_low_of_small_range g _ (projective_reduction_span_singleton h hG d), O.T.low_congr_eventually (projective_reduction_span_singleton h hG _) e]

theorem adjoint_fixes_chart {g : fib_100 p j} {i : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g i) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) (hi : etale_chart_condition_1 p i φ) :
    O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := exists_even_variable_support h hG hφ hi
  rw [O.functional_eq_transfer φ hφ, O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul, on _ _ (renaming_of_generated_algebra even_embedding two_le_prime_pow_succ hg) hI.symm]

theorem fiber_bilinear_form_nonneg (g : fib_100 p j) (i : ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) : 0 ≤ matrix_family_bilinear_form (O.fiber_coordinate g i) (O.Z.F 1 d) := by
  have hG' := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have h_le_391 := local_test_integral_sq h hG (reduce_fiber_coordinate_ne_zero g i)
  have h_loc_23413 : isi_100 (O.fiber_coordinate g i) ^ 2 = j * det_scaled_evaluations_eq_smul η := by rw [(norm_pairing_dist_of_sum_eq_zero (O.compatible_pair_of_fiber h hG g i)).1, O.transfer_preserves_size, h_le_391]
  have h_loc_20774 := O.frame_norm_sq_eq_log_prime h hG hd
  have pos : 0 ≤ Real.log p + j * det_scaled_evaluations_eq_smul η := by rw [← h_loc_23413, ← h_loc_20774]; positivity
  have le : dist (O.fiber_coordinate g i) (O.Z.F 1 d) ≤ √(Real.log p + j * det_scaled_evaluations_eq_smul η) := by
    rw [O.direction_eq_low_span d hd]
    refine O.T.dist_low_le_of_eventually (small_range_erase h hG g i) (projective_reduction_span_singleton h hG d) ?_
    filter_upwards [fiber_reduction_erase h hG g i, eventually_span_singleton_le_bound d, finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := lifting_coefficient_eq h hG n
    rw [pairing_self_eq_norm_sq, hV, norm_add_sq_1, h_le_391, bilinear_form_eq_zero_of_polar_1 hG'.1 (power_series_condition_of_bounded hG'.2) (uniform_criterion_erase h hG g i _)] at e₁
    have e₂ := sum_bilinear_form_le (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g k))
    rw [Finset.sum_congr rfl fun k hk => period_pairing_successor h hG hB (reduce_fiber_coordinate_ne_zero g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), matrix_family_pairing_comm] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_symm_integral, line_norm_sq_formula h hG hd hB, fiber_reduction_term]
    rw [fiber_reduction_term] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [dist_sq_eq_symm_integral, h_loc_23413, h_loc_20774] at this
  linarith

include hγ
theorem map_step_move (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.F γ (reduce_finsupp_mod_prime a)) = O.Z.F γ (reduce_finsupp_mod_prime (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_limit_model_of_coprime_sequences g
  obtain ⟨i, hi⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  rw [← hc]
  refine (O.Z.normalized_action_pair_condition O.Z (cone_map_pair O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.adjoint_fiber_action h hG g hc (ne_zero_of_not_compatible hd)
  · rw [chart_comp_symm_eq_self hi hc hφ']
    exact O.adjoint_fixes_chart h hG hi hφ hφ'

theorem reduction_span_bound {i : ℕ} {u : W.M.F} (hu : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding i) u)
    (hz : ∀ d, ¬ lattice_atlas_compatible p i d → ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) u ≤ matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) u)
    {d : finite_coordinate_space p} (hd : d ≠ 0) : 0 ≤ matrix_family_bilinear_form (O.Z.F γ d) (O.transfer_invariant_valuation_predicate u) := by
  rw [matrix_family_pairing_comm]
  refine (O.Z.con_100 (nonneg_bilinear_closed_fiber_cone O.T.mass (O.transfer_invariant_valuation_predicate u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.transfer_pairing_of_eventual_bound h hG (ne_zero_of_not_compatible hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := exists_even_variable_support h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.functional_eq_transfer φ hφ, matrix_family_pairing_comm]
    exact (bilinear_eq_zero_of_disjoint_support hI.symm (chart_measure_supported_on_image h hG hφ).1 on hu).ge.trans (O.bilinear_form_le_transfer_1 _ _)

theorem localized_indicator_weight_sub_eq {i : ℕ} {u : W.M.F} (hu : bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding i)) u) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    0 ≤ matrix_family_bilinear_form (O.Z.F γ d) (O.transfer_invariant_valuation_predicate u) := by
  refine O.reduction_span_bound h hG hγ (hu.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := reduce_finsupp_surjective (j := j) d
  obtain ⟨g, rfl, hg⟩ := exists_prescribed_fraction_prefix hd
  exact (fibre_reduction_pairing h hG (uniform_polynomial_criterion_of_embedding hg hu)).mono fun _ hn => hn.1.ge

theorem matrix_pairing_nonneg {g : fib_100 p j} {i : ℕ} {u : W.M.F} (hu : (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition u)
    (hz : ∀ᶠ n in atTop, ∀ AnalyticParametrization ≤ period_map_absolute_value_bound p n, matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization n) u = 0) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    0 ≤ matrix_family_bilinear_form (O.Z.F γ d) (O.transfer_invariant_valuation_predicate u) := by
  obtain ⟨n, hn, hi⟩ := ((finitary_linear_group.eventually_finitary_condition g).and (eventually_gt_atTop i)).exists
  refine O.reduction_span_bound h hG hγ (power_series_supported_on_prime_indices hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, eventually_span_singleton_le_bound d] with m hm hB
  rw [← residue_set_bot h hG, hm _ hB, hm _ bot_le]

theorem weighted_matrix_condition_and_pairing_zero (g : fib_100 p j) (i : ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) (O.Z.F γ d) ∧ matrix_family_bilinear_form (O.fiber_coordinate g i) (O.Z.F γ d) = 0 := by
  obtain ⟨adj_100, off⟩ := O.fiber_compatibility_and_weight h hG g i
  obtain ⟨n, hn, hi⟩ := ((finitary_linear_group.eventually_finitary_condition g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ matrix_family_bilinear_form (O.fiber_coordinate g i) (O.Z.F γ d) := by
    refine (O.Z.con_100 (nonneg_bilinear_closed_fiber_cone O.T.mass (O.fiber_coordinate g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.fiber_bilinear_form_nonneg h hG g i (ne_zero_of_not_compatible hd)
    · obtain ⟨I, hI, on⟩ := exists_even_variable_support h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (uniform_polynomial_criterion_of_support hn hi hI on)
      rw [adj_100.filtration_split_iff, matrix_family_pairing_comm, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.functional_eq_transfer φ hφ, matrix_family_pairing_comm]
      exact k.ge
  have h₂ := ((O.image_condition_of_nonzero_reduction h hG (reduce_fiber_coordinate_ne_zero g i)).frame_vanishing_and_independence hγ).1 d hd
  have h₃ := adj_100.bilinear_le_adjoint_transform (O.Z.F γ d)
  rw [adj_100.filtration_split_iff]
  rw [matrix_family_pairing_comm] at h₁ h₂
  rw [matrix_family_pairing_comm (O.fiber_coordinate g i)]
  constructor <;> linarith
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis

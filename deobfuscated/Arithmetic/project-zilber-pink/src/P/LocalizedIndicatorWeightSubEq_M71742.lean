module

public import P.PairingAddOfComplementary_M69292

import P.FinsetSumCharacterCongr_M31861

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (nonneg_bilinear_closed_fiber_cone weighted_matrix_closed_cone additive_pairing_cone_pair map_binary_sum map_preserves_bilinear_form_1 induced_map_isometry)
export _root_.Ari_102.PrimeLocalAnalysis (map_cone_smul cone_map_zero)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeLinearIndependence_1

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {Γ : Type} [Group Γ] (a : AdmissibleSubobjectAction Γ M) (g : Γ)

theorem map_preserves_bilinear_form (x y : M.F) : matrix_family_bilinear_form (a.adjoint_sub_eq_smul_imaginary_unit g x) (a.adjoint_sub_eq_smul_imaginary_unit g y) = matrix_family_bilinear_form x y := map_preserves_bilinear_form_1 _ _ x y

theorem cone_map_pair : ClosedPairedBoxCone {x : M.F × M.F | a.adjoint_sub_eq_smul_imaginary_unit g x.1 = x.2} := by
  refine ⟨cone_map_zero _ _, fun c x x' (hx : a.adjoint_sub_eq_smul_imaginary_unit g x = x') => hx ▸ map_cone_smul _ _ c x,
    fun x x' y y' (hx : a.adjoint_sub_eq_smul_imaginary_unit g x = x') (hy : a.adjoint_sub_eq_smul_imaginary_unit g y = y') => hx ▸ hy ▸ map_binary_sum _ _ x y,
    isClosed_eq ((induced_map_isometry _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (measure_hom_of_singleton_bounds p _ _ _ (a.hom g) (a.eta_100 g Unit)).symm.trans
      (finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
  rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]
  exact hz w hw

end PrimeLinearIndependence_1

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearModel

variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bounded_on_fundamental_interval p γ)

open PrimeLinearIndependence_1

include h hG

theorem adjoint_fiber_action (g : fib_100 p j) {c : residue_linear_subgroup p} (hc : ∀ a, c.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) {d : finite_coordinate_space p}
    (hd : d ≠ 0) :
    O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.direction_eq_low_span _ hd, O.direction_eq_low_span _ hcd, O.T.map_low_of_small_range g _ (projective_reduction_span_singleton h hG d)]
  refine (O.T.low_congr_eventually (projective_reduction_span_singleton h hG (c.1 d)) ?_).symm
  filter_upwards [finitary_linear_group.eventually_finitary_condition g, eventually_span_singleton_le_bound d] with n hn hB
  rw [fiber_action_eq_lie_smul, smul_projective_reduction_family h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem adjoint_fixes_chart {g : fib_100 p j} {i : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g i) {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ)
    (hi : etale_chart_condition_1 p i φ) : O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := exists_even_variable_support h hG hφ hi
  rw [O.functional_eq_transfer φ hφ, O.T.smul_transfer_eq_transfer_smul, fiber_action_eq_lie_smul, hy _ _ (renaming_of_generated_algebra even_embedding two_le_prime_pow_succ hg) hI.symm]

theorem fiber_bilinear_form_nonneg (g : fib_100 p j) (i : ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    0 ≤ matrix_family_bilinear_form (O.fiber_coordinate g i) (O.Z.F 1 d) := by
  have h_ne_zero_631 := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have hw := local_test_integral_sq h hG (reduce_fiber_coordinate_ne_zero g i)
  have key : ∀ᶠ n in atTop, dist (fiber_reduction_term G g ((Finset.range n).erase i)) (lifting_coefficient_condition G n) = √(j * det_scaled_evaluations_eq_smul η) ∧
      dist (fiber_reduction_term G g ((Finset.range n).erase i)) (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * det_scaled_evaluations_eq_smul η) := by
    filter_upwards [fiber_reduction_erase h hG g i, finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop i,
      eventually_span_singleton_le_bound d] with n hV hn hi hB
    set x := fiber_reduction_term G g ((Finset.range n).erase i)
    have h0 : matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) x = 0 := bilinear_form_eq_zero_of_polar_1 h_ne_zero_631.1 (power_series_condition_of_bounded h_ne_zero_631.2) (uniform_criterion_erase h hG g i _)
    have hxx : isi_100 x ^ 2 = n * (j * det_scaled_evaluations_eq_smul η) - j * det_scaled_evaluations_eq_smul η := by
      have h_le_4700 := lifting_coefficient_eq h hG (G := G) n; rw [pairing_self_eq_norm_sq, hV, norm_add_sq_1, h0, hw] at h_le_4700; linarith
    have hxV : matrix_family_bilinear_form x (lifting_coefficient_condition G n) = isi_100 x ^ 2 := by
      rw [hV, (additive_pairing_cone_pair (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, matrix_family_pairing_comm, h0, pairing_self_eq_norm_sq, zero_add]
    have hsum : (n - 1 : ℝ) * (j * det_scaled_evaluations_eq_smul η) ≤ matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (sum_bilinear_form_le _ _ _)
      rw [Finset.sum_congr rfl fun l hl => period_pairing_successor h hG hB (reduce_fiber_coordinate_ne_zero g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [dist_sq_eq_symm_integral, hxx, line_norm_sq_formula h hG hd hB, matrix_family_pairing_comm]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_symm_integral, hxV, ← pairing_self_eq_norm_sq (lifting_coefficient_condition G n), lifting_coefficient_eq h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * det_scaled_evaluations_eq_smul η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.fiber_coordinate g i) _ ≤ _ from O.direction_eq_low_span d hd ▸
    O.T.dist_low_le_of_eventually (small_range_erase h hG g i) (projective_reduction_span_singleton h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [dist_sq_eq_symm_integral, show isi_100 (O.fiber_coordinate g i) = _ from O.T.norm_sq_eq_rank_difference_mul (small_range_erase h hG g i)
    (key.mono fun _ hn => hn.1), O.frame_norm_sq_eq_log_prime h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem map_step_move (g : fib_100 p j) {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) :
    O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.F γ (reduce_finsupp_mod_prime a)) = O.Z.F γ (reduce_finsupp_mod_prime (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_limit_model_of_coprime_sequences g
  obtain ⟨n, hn⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  have hcone := O.Z.normalized_action_pair_condition O.Z (cone_map_pair O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (reduce_finsupp_mod_prime a) ha
  · exact fun d hd => O.adjoint_fiber_action h hG g hc (by rintro rfl; exact hd (by simp [lattice_atlas_compatible]))
  · intro φ hφ over_object
    show O.T.b.adjoint_sub_eq_smul_imaginary_unit g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [chart_comp_symm_eq_self hn hc over_object]
    exact O.adjoint_fixes_chart h hG hn hφ over_object

theorem reduction_span_bound {i : ℕ} {u : W.M.F} (hu : supported_on_variables (prime_measure_indices (p ^ (j + 1)) even_embedding i) u)
    (hz : ∀ d, ¬ lattice_atlas_compatible p i d → ∀ᶠ n in atTop,
      matrix_family_bilinear_form (lifting_coefficient_condition G n) u ≤ matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) u)
    {d : finite_coordinate_space p} (hd : d ≠ 0) : 0 ≤ matrix_family_bilinear_form (O.Z.F γ d) (O.transfer_invariant_valuation_predicate u) := by
  have hcone := O.Z.con_100 (nonneg_bilinear_closed_fiber_cone O.T.mass (O.transfer_invariant_valuation_predicate u)) i ?_ ?_ hγ
  · rw [matrix_family_pairing_comm]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.transfer_pairing_of_eventual_bound h hG (by rintro rfl; exact hd' (by simp [lattice_atlas_compatible])) (hz d' hd')
  · intro φ hφ over_object
    show 0 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.Z.H 1 φ)
    rw [O.functional_eq_transfer φ hφ]
    obtain ⟨I, hdisj, h_loc_9472⟩ := exists_even_variable_support h hG hφ over_object
    have h0 : matrix_family_bilinear_form u (chart_measure_element D η l G φ) = 0 :=
      (matrix_family_pairing_comm _ _).trans (bilinear_eq_zero_of_disjoint_support hdisj.symm (chart_measure_supported_on_image h hG hφ).1 h_loc_9472 hu)
    exact h0 ▸ O.bilinear_form_le_transfer_1 u (chart_measure_element D η l G φ)

theorem localized_indicator_weight_sub_eq {i : ℕ} {u : W.M.F} (hu : bou_100 (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding i)) u) {d : finite_coordinate_space p}
    (hd : d ≠ 0) :
    0 ≤ matrix_family_bilinear_form (O.Z.F γ d) (O.transfer_invariant_valuation_predicate u) := by
  refine O.reduction_span_bound h hG hγ (hu.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := reduce_finsupp_surjective (j := j) d'
  obtain ⟨g, hga, hei_109⟩ := exists_prescribed_fraction_prefix hd'
  filter_upwards [fibre_reduction_pairing h hG (uniform_polynomial_criterion_of_embedding hei_109 hu)] with n hn
  exact hga ▸ hn.1.ge

theorem matrix_pairing_nonneg {g : fib_100 p j} {i : ℕ} {u : W.M.F} (hu : (fiber_nilpotent_generators_1 even_embedding g i).power_series_evaluation_condition u)
    (hz : ∀ᶠ n in atTop, ∀ AnalyticParametrization ≤ period_map_absolute_value_bound p n, matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization n) u = 0) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    0 ≤ matrix_family_bilinear_form (O.Z.F γ d) (O.transfer_invariant_valuation_predicate u) := by
  obtain ⟨n, hn, hi⟩ := ((finitary_linear_group.eventually_finitary_condition g).and (eventually_gt_atTop i)).exists
  refine O.reduction_span_bound h hG hγ (power_series_supported_on_prime_indices hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, eventually_span_singleton_le_bound d'] with m hm hB
  rw [← residue_set_bot h hG, hm _ bot_le, hm _ hB]

theorem weighted_matrix_condition_and_pairing_zero (g : fib_100 p j) (i : ℕ) {d : finite_coordinate_space p} (hd : d ≠ 0) :
    Mri_100.weighted_witt_matrix_condition (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) (O.Z.F γ d) ∧ matrix_family_bilinear_form (O.fiber_coordinate g i) (O.Z.F γ d) = 0 := by
  obtain ⟨h_loc_8599, hoff⟩ := O.fiber_compatibility_and_weight h hG g i
  have h_ne_zero_1097 := O.image_condition_of_nonzero_reduction h hG (reduce_fiber_coordinate_ne_zero g i)
  obtain ⟨n, hn, combine_arithmetic_bounds⟩ := ((finitary_linear_group.eventually_finitary_condition g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.con_100 (weighted_matrix_closed_cone O.T.mass h_loc_8599) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (h_ne_zero_1097.frame_vanishing_and_independence hγ).1 d hd
    rw [matrix_family_pairing_comm] at h0 ⊢
    linarith [(h_loc_8599.filtration_split_iff _).1 (hcone.1 d hd)]
  · intro d' hd'
    have has_matrix_derivative_at_ratio : d' ≠ 0 := by rintro rfl; exact hd' (by simp [lattice_atlas_compatible])
    have h0 := (h_ne_zero_1097.frame_vanishing_and_independence PrimeMeasureEstimates_1.measurable_bounded_one).1 d' has_matrix_derivative_at_ratio
    have h1 := O.fiber_bilinear_form_nonneg h hG g i has_matrix_derivative_at_ratio
    rw [matrix_family_pairing_comm] at h0 h1
    exact (h_loc_8599.filtration_split_iff _).2 (by linarith [h_loc_8599.bilinear_le_adjoint_transform (O.Z.F 1 d')])
  · intro φ hφ over_object
    show Mri_100.weighted_witt_matrix_condition (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) (O.Z.H 1 φ)
    rw [O.functional_eq_transfer φ hφ]
    obtain ⟨I, hdisj, h_loc_9472⟩ := exists_even_variable_support h hG hφ over_object
    exact (hoff _ (uniform_polynomial_criterion_of_support hn combine_arithmetic_bounds hdisj h_loc_9472)).1

end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

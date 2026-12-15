module

public import P.TransferInvariantValuationPredicate_M80799
import P.FinsetSumCharacterCongr_M31861

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (bilinear_form_eq_zero_of_polar_1 small_range_sequence_add_left)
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
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearModel
variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : measurable_bounded_on_fundamental_interval p γ)
open PrimeLinearIndependence_1

private theorem pairing_add_of_complementary (x y : W.M.F) : matrix_family_bilinear_form (x ⊞₂ y) x = isi_100 x ^ 2 + matrix_family_bilinear_form x y := by
  rw [matrix_family_pairing_comm, matrix_family_bilinear_form, norm_add_sq_1, dist_add_right_1]; ring
omit [W.IsDense] in
theorem transfer_preserves_size (u : W.M.F) : isi_100 (O.transfer_invariant_valuation_predicate u) = isi_100 u :=
  O.T.transfer_invariant_valuation_predicate.integral_test_invariant_2 u
omit [W.IsDense] in
theorem bilinear_form_le_transfer_1 (u u' : W.M.F) : matrix_family_bilinear_form u u' ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') :=
  O.T.transfer_invariant_valuation_predicate.bilinear_le_adjoint_transform u u'
include h hG
theorem transfer_pairing_of_eventual_bound {d : finite_coordinate_space p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) u ≤ matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.Z.F 1 d) := by
  rw [matrix_family_pairing_comm, O.direction_eq_low_span d hd]
  exact O.T.adjoint_linear_form_identity (projective_reduction_span_singleton h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem frame_norm_sq_eq_log_prime {d : finite_coordinate_space p} (hd : d ≠ 0) : isi_100 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.direction_eq_low_span d hd, O.T.norm_sq_eq_rank_difference_mul (projective_reduction_span_singleton h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_singleton_le_bound d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_symm_integral, line_norm_sq_formula h hG hd hn, ← pairing_self_eq_norm_sq, lifting_coefficient_eq h hG n, matrix_family_pairing_comm,
    reduction_family_degree h hG hn]
  ring_nf
theorem total_mass_eq_log_prime : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.bilinear_form_eq_integral_mul (measurable_bounded_on_fundamental_interval.const 1) (measurable_bounded_on_fundamental_interval.const 1) (reduce_fiber_coordinate_ne_zero (1 : fib_100 p j) 0)
  erw [pairing_self_eq_norm_sq, O.frame_norm_sq_eq_log_prime h hG (reduce_fiber_coordinate_ne_zero _ 0)] at e
  simp [e, Measure.real]
theorem image_condition_of_nonzero_reduction {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : O.Z.independence_condition (O.G' a) := by
  refine O.Z.independence_of_nonneg_pairings (fun d hd => O.transfer_pairing_of_eventual_bound h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [linear_coeff_up_succ h hG ha, eventually_span_singleton_le_bound d, support_eventually_subset_range a] with n e hn hs
    exact (e.trans (period_pairing_successor h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (support_eventually_subset_range a))
  have hs := (hn n le_rfl).2
  obtain ⟨adj_100, -, -, -, h_loc_3277⟩ := compatible_of_generated_action h hG (PrimeMeasureTheory_1.exists_bounded_weight_map n)
  have := (adj_100.filtration_split_iff _).1 (h_loc_3277 a ha hs)
  rw [reduction_coefficient, matrix_family_pairing_comm _ (projective_reduction_family G _ n), period_pairing_successor h hG le_rfl ha hs] at this
  rw [O.functional_eq_transfer φ hφ, chart_measure_eq_of_tail_zero h hG hφ fun i hi => (hn i hi).1, chart_reduction_value]
  refine le_trans ?_ ((pairing_box_add_of_opposite _ _ _).trans (O.bilinear_form_le_transfer_1 _ _))
  rw [matrix_family_pairing_comm, period_pairing_successor h hG inf_le_right ha hs]
  linarith
theorem transfer_independence {y : W.M.F} (hy : prime_level_condition_1 p j y) : O.Z.independence_condition (O.transfer_invariant_valuation_predicate y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have geometric_reduction_of_scalar_tower : ∀ n, Disjoint (prime_measure_indices (p ^ (j + 1)) even_embedding n) I := fun n =>
    Finset.disjoint_left.2 (by simp [prime_measure_indices, hoff])
  refine O.Z.independence_of_nonneg_pairings (fun d hd => O.transfer_pairing_of_eventual_bound h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_singleton_le_bound d] with n hn
    rw [← residue_set_bot h hG,
      bilinear_eq_zero_of_disjoint_support (geometric_reduction_of_scalar_tower n) (matrix_form_nonneg_of_bound h hG bot_le).1 (PrimeMeasureTheory_1.projective_reduction_compatibility h hG bot_le) hI,
      bilinear_eq_zero_of_disjoint_support (geometric_reduction_of_scalar_tower n) (matrix_form_nonneg_of_bound h hG hn).1 (PrimeMeasureTheory_1.projective_reduction_compatibility h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.functional_eq_transfer φ hφ, matrix_family_pairing_comm]
  exact (bilinear_eq_zero_of_disjoint_support (geometric_reduction_of_scalar_tower d₀) (chart_measure_supported_on_image h hG hφ).1 ((chart_measure_supported_on_image h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.bilinear_form_le_transfer_1 _ _)
theorem compatible_pair_of_fiber (g : fib_100 p j) (i : ℕ) : Mri_100.compatible_ring_filtrations (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) := by
  have hV := fiber_reduction_erase h hG g i
  have integral_mem_local_ring : SmallRangeSequence (lifting_coefficient_condition G) fun n => fiber_reduction_term G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) :=
    (small_range_sequence_add_left (lifting_coefficient_condition G) 0).congr (hV.mono fun n hn => by rw [zero_box_add_1, hn, binary_sum_comm])
  rw [Mri_100.compatible_ring_filtrations, fiber_coordinate, binary_sum_comm, O.T.low_add_constant (small_range_erase h hG g i) integral_mem_local_ring (hV.mono fun n hn => by
    rw [binary_sum_comm, hn, pairing_self_eq_norm_sq, norm_add_sq_1, pairing_add_of_complementary, binary_sum_comm, pairing_add_of_complementary, matrix_family_pairing_comm]; ring),
    ← O.T.low_eq_zero]
  exact O.T.low_congr_eventually integral_mem_local_ring (hV.mono fun n hn => (binary_sum_comm _ _).trans hn.symm)
theorem fiber_coordinate_pairing (g : fib_100 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ matrix_family_bilinear_form (fiber_reduction_term G g ((Finset.range n).erase i)) u - matrix_family_bilinear_form (lifting_coefficient_condition G n) u) :
    r ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.fiber_coordinate g i) := by
  rw [matrix_family_pairing_comm, fiber_coordinate]
  exact O.T.adjoint_linear_form_identity (small_range_erase h hG g i) u hu
theorem fiber_compatibility_and_weight (g : fib_100 p j) (i : ℕ) : Mri_100.compatible_ring_filtrations (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) ∧
    ∀ u, (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W u →
      Mri_100.weighted_witt_matrix_condition (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) (O.transfer_invariant_valuation_predicate u) ∧ matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) (O.transfer_invariant_valuation_predicate u) = 0 := by
  have adj_100 := O.compatible_pair_of_fiber h hG g i
  refine ⟨adj_100, fun u hu => ?_⟩
  have h_loc_1919 := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have h₁ := (bilinear_form_eq_zero_of_polar_1 h_loc_1919.1 (power_series_condition_of_bounded h_loc_1919.2) hu).ge.trans (O.bilinear_form_le_transfer_1 _ u)
  have h₂ := O.fiber_coordinate_pairing h hG g i ((fibre_reduction_pairing h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := adj_100.bilinear_le_adjoint_transform (O.transfer_invariant_valuation_predicate u)
  rw [matrix_family_pairing_comm] at h₃
  exact ⟨(adj_100.filtration_split_iff _).2 (by rw [matrix_family_pairing_comm]; linarith), by linarith⟩
theorem exponential_bound_of_coefficient_estimate {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : O.transfer_invariant_valuation_predicate (reduction_compatible_succ G (even_coordinate_form a)) = O.G' a ⊞₂ O.Z.F 1 (reduce_finsupp_mod_prime a) := by
  obtain ⟨g, rfl⟩ := exists_fiber_lift ha
  have key : ∀ᶠ n in atTop, reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) ⊞₂ lifting_coefficient_condition G n =
      projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)}) n ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) := by
    filter_upwards [lifting_coefficient_eq_fiber_term h hG g, finitary_linear_group.eventually_finitary_condition g, eventually_gt_atTop 0] with n hV hg h0
    have h_loc_23187 := Finset.mem_range.2 h0
    erw [index_eq_of_invariant_span h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, PrimeMeasureTheory_1.character_sum_eq_range,
      hV.2, fiber_reduction_term,
      binary_sum_comm, (PrimeMeasureTheory_1.pairing_sum_character (PrimeMeasureTheory_1.linear_independent_reduced_pair g _)
        (fun k _ => PrimeMeasureTheory_1.combined_coordinates_mem_range h hG (c := False) (PrimeMeasureTheory_1.siegel_uniformization_of_fibre g k)) h_loc_23187
        (PrimeMeasureTheory_1.polar_pair_of_generators h hG (c' := True) (PrimeMeasureTheory_1.siegel_uniformization_of_fibre g 0))).2,
      (PrimeMeasureTheory_1.pairing_sum_character (PrimeMeasureTheory_1.linear_independent_reduced_pair g _)
        (fun k _ => PrimeMeasureTheory_1.combined_coordinates_mem_range h hG (c := k ∈ ({0} : Finset ℕ))
          (PrimeMeasureTheory_1.siegel_uniformization_of_fibre g k)) h_loc_23187
        (PrimeMeasureTheory_1.polar_pair_of_generators h hG (c' := False) (PrimeMeasureTheory_1.siegel_uniformization_of_fibre g 0))).2]
    exact finset_sum_character_congr_1 fun k _ => by split_ifs <;> simp_all [PrimeMeasureTheory_1.field_range_le_of_ratios_generate, binary_sum_comm]
  have e := O.T.low_add_constant (projective_reduction_span_singleton h hG (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0))) ((small_range_sequence_add_left _ _).congr key) (by
    filter_upwards [key, eventually_span_singleton_le_bound (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)), linear_coeff_reduction_succ h hG ha, linear_coeff_up_succ h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, binary_sum_comm _ (lifting_coefficient_condition G n), matrix_family_pairing_comm, pairing_add_of_complementary, ← pairing_self_eq_norm_sq, lifting_coefficient_eq h hG n, e₁,
      reduction_family_degree h hG hB, e₂])
  rw [O.direction_eq_low_span _ ha, binary_sum_comm, e, ← O.T.low_congr_eventually (small_range_sequence_add_left _ _) key]
  exact O.T.height_bound_homogeneous_triple _
end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis

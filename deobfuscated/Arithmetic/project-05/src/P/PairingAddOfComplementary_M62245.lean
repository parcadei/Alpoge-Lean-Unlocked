module

public import P.TransferInvariantValuationPredicate_M52157
import P.FinsetSumCharacterCongr_M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearModel
variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ)
open PrimeLinearIndependence_1

omit [W.IsDense] in
theorem transfer_preserves_size (u : W.M.F) : isi_100 (O.transfer_invariant_valuation_predicate u) = isi_100 u := (Mri_100.pairing_le_and_norm_eq _ _ _ u u).2
omit [W.IsDense] in
theorem bilinear_form_le_transfer_1 (u u' : W.M.F) : matrix_family_bilinear_form u u' ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') := (Mri_100.pairing_le_and_norm_eq _ _ _ u u').1

include h hG
theorem transfer_pairing_of_eventual_bound {d : finite_coordinate_space p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, matrix_family_bilinear_form (lifting_coefficient_condition G n) u ≤ matrix_family_bilinear_form (projective_reduction_family G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.Z.F 1 d) := by
  rw [O.direction_eq_low_span d hd, matrix_family_pairing_comm]
  exact O.T.adjoint_linear_form_identity (projective_reduction_span_singleton h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem frame_norm_sq_eq_log_prime {d : finite_coordinate_space p} (hd : d ≠ 0) : isi_100 (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.direction_eq_low_span d hd, O.T.norm_sq_eq_rank_difference_mul (projective_reduction_span_singleton h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_singleton_le_bound d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_symm_integral, line_norm_sq_formula h hG hd hn, ← pairing_self_eq_norm_sq, lifting_coefficient_eq h hG, matrix_family_pairing_comm, reduction_family_degree h hG hn]
  congr 1
  ring

theorem total_mass_eq_log_prime : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : finite_coordinate_space p) ≠ 0 := by simp
  have := O.Z.bilinear_form_eq_integral_mul (γ := 1) (γ' := 1) (measurable_bounded_on_fundamental_interval.const 1) (measurable_bounded_on_fundamental_interval.const 1) hd
  rw [pairing_self_eq_norm_sq, O.frame_norm_sq_eq_log_prime h hG hd] at this
  simp [this]

theorem image_condition_of_nonzero_reduction {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : O.Z.independence_condition (O.G' a) := by
  refine O.Z.independence_of_nonneg_pairings (fun d hd => O.transfer_pairing_of_eventual_bound h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_singleton_le_bound d, support_eventually_subset_range a, linear_coeff_up_succ h hG ha] with n hn ha' e
    rw [e, period_pairing_successor h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((etale_chart_condition.eventually_chart_single_eq_zero hφ).and (support_eventually_subset_range a)).exists
    have one : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨adj_100, -, -, -, the_104⟩ := compatible_of_generated_action h hG one
    have e := (adj_100.filtration_split_iff _).1 (the_104 a ha ha')
    have e₁ : matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form a)) (reduction_coefficient G n) = j * det_scaled_evaluations_eq_smul η := by rw [matrix_family_pairing_comm, reduction_coefficient, period_pairing_successor h hG le_rfl ha ha']
    have e₂ : matrix_family_bilinear_form (G.up (j + 1) (even_coordinate_form a)) (projective_reduction_family G (LinearMap.ker φ ⊓ period_map_absolute_value_bound p n) n) = j * det_scaled_evaluations_eq_smul η := by
      rw [matrix_family_pairing_comm, period_pairing_successor h hG inf_le_right ha ha']
    rw [O.functional_eq_transfer φ hφ, chart_measure_eq_of_tail_zero h hG hφ hn]
    refine le_trans (le_trans ?_ (pairing_box_add_of_opposite _ _ _)) (O.bilinear_form_le_transfer_1 _ _)
    linarith

theorem transfer_independence {y : W.M.F} (hy : prime_level_condition_1 p j y) : O.Z.independence_condition (O.transfer_invariant_valuation_predicate y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have disjoint_span_image_1 : ∀ s : Finset ℕ, Disjoint (s.image fun i => sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ AnalyticParametrization ≤ period_map_absolute_value_bound p n, matrix_family_bilinear_form (projective_reduction_family G AnalyticParametrization n) y = 0 := fun n AnalyticParametrization hB =>
    bilinear_eq_zero_of_disjoint_support (disjoint_span_image_1 _) (matrix_form_nonneg_of_bound h hG hB).1 ((matrix_form_nonneg_of_bound h hG hB).2.1.supported_on_of_depends_on (finite_coordinate_projection_depends_on _)) hI
  refine O.Z.independence_of_nonneg_pairings (fun d hd => O.transfer_pairing_of_eventual_bound h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [eventually_span_singleton_le_bound d] with n hn
    rw [← residue_set_bot h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (etale_chart_condition.eventually_chart_single_eq_zero hφ).exists
    have on := (chart_measure_supported_on_image h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.functional_eq_transfer φ hφ, matrix_family_pairing_comm]
    exact (bilinear_eq_zero_of_disjoint_support (disjoint_span_image_1 _) (chart_measure_supported_on_image h hG hφ).1 on hI).ge.trans (O.bilinear_form_le_transfer_1 _ _)

theorem compatible_pair_of_fiber (g : fib_100 p j) (i : ℕ) : Mri_100.compatible_ring_filtrations (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) := by
  have hG' := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have h_loc_5156 : SmallRangeSequence (lifting_coefficient_condition G) (lifting_coefficient_condition G) := (small_range_sequence_add_left (lifting_coefficient_condition G) 0).congr (Eventually.of_forall fun _ => zero_box_add_1 _)
  have e : ∀ᶠ n in atTop, lifting_coefficient_condition G n = fiber_reduction_term G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) :=
    (fiber_reduction_erase h hG g i).mono fun _ hn => hn.trans (binary_sum_comm _ _)
  rw [Mri_100.compatible_ring_filtrations, binary_sum_comm, fiber_coordinate, O.T.low_add_constant (small_range_erase h hG g i) (h_loc_5156.congr e), ← O.T.low_congr_eventually h_loc_5156 e,
    O.T.low_eq_zero]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (additive_pairing_cone_pair (fiber_reduction_term G g ((Finset.range n).erase i)) (G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem fiber_coordinate_pairing (g : fib_100 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ matrix_family_bilinear_form (fiber_reduction_term G g ((Finset.range n).erase i)) u - matrix_family_bilinear_form (lifting_coefficient_condition G n) u) :
    r ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.fiber_coordinate g i) := by
  rw [matrix_family_pairing_comm]
  exact O.T.adjoint_linear_form_identity (small_range_erase h hG g i) u hu

theorem fiber_compatibility_and_weight (g : fib_100 p j) (i : ℕ) : Mri_100.compatible_ring_filtrations (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) ∧
    ∀ u, (fiber_nilpotent_generators_1 even_embedding g i).uniform_polynomial_criterion W u → Mri_100.weighted_witt_matrix_condition (O.G' (exists_fraction_of_adjoin_eq g i)) (O.fiber_coordinate g i) (O.transfer_invariant_valuation_predicate u) ∧ matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) (O.transfer_invariant_valuation_predicate u) = 0 := by
  have adj_100 := O.compatible_pair_of_fiber h hG g i
  refine ⟨adj_100, fun u hu => ?_⟩
  have hG' := up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g i)
  have h₁ : 0 ≤ matrix_family_bilinear_form (O.G' (exists_fraction_of_adjoin_eq g i)) (O.transfer_invariant_valuation_predicate u) := (bilinear_form_eq_zero_of_polar_1 hG'.1 (power_series_condition_of_bounded hG'.2) hu).ge.trans (O.bilinear_form_le_transfer_1 _ _)
  have h₂ := O.fiber_coordinate_pairing h hG g i ((fibre_reduction_pairing h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := adj_100.bilinear_le_adjoint_transform (O.transfer_invariant_valuation_predicate u)
  rw [adj_100.filtration_split_iff, matrix_family_pairing_comm (O.G' _)] at *
  constructor <;> linarith

theorem exponential_bound_of_coefficient_estimate {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : O.transfer_invariant_valuation_predicate (reduction_compatible_succ G (even_coordinate_form a)) = O.G' a ⊞₂ O.Z.F 1 (reduce_finsupp_mod_prime a) := by
  have e : ∀ᶠ n in atTop, reduction_compatible_succ G (even_coordinate_form a) ⊞₂ lifting_coefficient_condition G n =
      projective_reduction_family G (Submodule.span (ZMod p) {reduce_finsupp_mod_prime a}) n ⊞₂ G.up (j + 1) (even_coordinate_form a) :=
    (support_eventually_subset_range a).mono fun _ => span_join_up_coordinate h hG ha
  rw [binary_sum_comm, O.direction_eq_low_span _ ha, O.T.low_add_constant (projective_reduction_span_singleton h hG _) ((small_range_sequence_add_left _ _).congr e), ← O.T.low_congr_eventually (small_range_sequence_add_left _ _) e,
    ← O.T.height_bound_homogeneous_triple]
  filter_upwards [e, linear_coeff_reduction_succ h hG ha, linear_coeff_up_succ h hG ha, eventually_span_singleton_le_bound (reduce_finsupp_mod_prime a)] with n hn hf hG' hB
  rw [← hn, hG', reduction_family_degree h hG hB, (additive_pairing_cone_pair (reduction_compatible_succ G (even_coordinate_form a)) (lifting_coefficient_condition G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, lifting_coefficient_eq h hG, add_comm]
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis

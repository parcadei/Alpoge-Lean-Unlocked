import P.CoordinateDataZero_M17789
import P.PowLeDyadicLogBound_M19756
import P.NormalizedCoordinatesMemAdjoin_M21430
import P.SquareRootErrorBound_M79862
import P.EqZeroOfDerivationRelation_M87397

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem residue_weight_coordinate_condition (hs : BoundedGeneratorDepths K dep τ) :
    endpoint_condition (fun β : FilteredNilpotentGenerators dep => lift_weight_coordinate K dep τ (β, false))
      fun β => (.inr (β, true) : residue_data K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (lift_weight_coordinate_injective hs e),
    fun β β' => scaled_index_ne_true (K := K) β β' (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))⟩

omit [DecidableEq ι] in
private theorem adapted_coefficients_reindex (hs : BoundedGeneratorDepths K dep τ) (ω : ι → ℝ≥0) (β : FilteredNilpotentGenerators dep)
    (hω : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) :
    (fun j => (extend_weight_by_zero K dep τ + extended_filtration_weight K dep τ ω) (lift_weight_coordinate K dep τ (β, false), j)) =
      fun j => (extend_weight_by_zero K dep τ + extended_filtration_weight K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, generator_matrix_coordinate_formula hs, (lift_weight_spec ω).1]
  simp [extend_weight_by_zero, extended_filtration_weight, normalized_weight_family, hω]

namespace PrimePowerLogWindow
variable {R : PrimeMeasureConfiguration K dep τ} {q : Nat.Primes} {m : ℕ}

theorem log_prime_residue_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (hg : PrimePowerLogWindow R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : configuration_permutation_subgroup) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : residue_family_comparison_1 (permute_configuration_1 g R.Z) (induced_residue_map (residue_parameter_index_perm K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.prime_weight_point q m ω) (R.prime_weight_point q m ω) ≤
      K.number_field_rank_parameter 10 * K.J := by
  have h_loc_11995 := h.one_le_number_field_log_bound_of_le_sixty (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.hundred_mul_pow_le_pow_1 (i := 0) (j := j + 1) j.succ_pos
  have hw := R.representation_data.large_parameter_bound_add h (R.lie_representation ω) (le_trans (by norm_num) (hQ 59))
  have h_loc_18451 := (hw.smul h g R.finite_index_condition_3.1).residue_condition_of_succ (i := 99) h hoff
  have h_loc_18587 := (LevelParameters.residue_transform_of_support_condition _ _ _ _ _ _ _
    (residue_weight_coordinate_condition hs) fun β => ?_).1 h_loc_18451
  · have extended_function_family := (LevelParameters.smooth_homogeneous_pair h (Z' := R.Z) g R.finite_index_condition_3 (fun x => (tagged_coordinate_size_and_weight h x).2)
      (coordinate_card_bounds h hs).1).2.1
    have hd := h_loc_18587.large_parameter_comparison h extended_function_family hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.number_field_rank_parameter 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have h_lt_44 : dist (g • R.prime_weight_point q m ω) (R.prime_weight_point q m ω) ≤ m * (7 * K.number_field_rank_parameter 60) := by
      unfold PrimeMeasureConfiguration.prime_weight_point
      rw [← (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 ProjectiveKobayashiChain.o).1]
      refine ((A.pl q).dist_fixed_tripotent_le _ _).trans ?_
      rw [NormalizedMeasureAction.permutation_smul, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, MetricCone.dist_smul_smul, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 := hg.hi.trans (sub_le_self _ h.degree_cost_le_iterate.1)
    have h_loc_19638 := h.hundred_mul_scale_le (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.prime_weight_point q m ω) (R.prime_weight_point q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.number_field_rank_parameter 60) := by
          nlinarith [mul_le_mul_of_nonneg_left h_lt_44 exh_100]
      _ ≤ K.prime_sum_constant_3 * (7 * K.number_field_rank_parameter 60) := by gcongr
      _ = 7 * (K.number_field_rank_parameter 73 * K.J) := by rw [mul_left_comm, K.log_bound_shift_identity]
      _ ≤ K.number_field_rank_parameter 10 * K.J := by nlinarith [h.scale_j_pos, h.log_scale_pos 73]
  · by_cases hω : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    · exact .inr fun l => (congrArg (norm_kronecker_eq_mul · l) (adapted_coefficients_reindex hs ω β hω)).le
    · exact .inl (hz _ hω)

end PrimePowerLogWindow

theorem LevelParameters.LargeParameterHypotheses.exists_prime_test_not_dvd (h : K.LargeParameterHypotheses) (hs : BoundedGeneratorDepths K dep τ)
    (nonneg_of_nonneg_on_cuts : List (ι → ℝ≥0)) (M : ℤ) (h_arg_14387 : nonneg_of_nonneg_on_cuts.length ≤ K.Q) (hM : M ≠ 0)
    (h_le_5587 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : PrimeTestData K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ nonneg_of_nonneg_on_cuts, (∀ l, ω l = τ l ∨ ω l = 0) → a.admissible_residue_weights ω := by
  have hu := h.large_parameter_bounds
  obtain ⟨R⟩ := h.exists_prime_measure_configuration hs
  obtain ⟨q, m, hg, hdvd, h_loc_15143⟩ := h.exists_prime_power_of_size_bound hs R nonneg_of_nonneg_on_cuts M h_arg_14387 hM h_le_5587
  obtain ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, move, homogeneous_component_mem_move, hoff⟩ := hg.exists_finite_congruence_representatives_1 hu hs
  have field_tower_derivation_property_of_uniformity (β : FilteredNilpotentGenerators dep) : tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ (β, true)) + K.measure_condition_3 ≤
      tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ (β, false)) := by
    have htop := (residue_index_bounds hs (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).2.1
    have : 0 ≤ (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) * K.prime_sum_constant_3 := by
      have := hu.prime_sum_constant_pos; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.scale_j_pos; positivity
    change K.measure_condition_3 + K.measure_condition_3 ≤ tagged_coordinate_weight K dep (scaled_filtration_equivariant_le K dep β (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)))
    rw [tagged_coordinate_weight_eq β htop]
    linarith [hu.degree_cost_le_iterate.2.2.2.1]
  refine ⟨⟨q, R.dis_101 q m, R.valuation_comparison_of_linear_forms, tagged_coordinate_weight K dep ∘ lift_weight_coordinate K dep τ,
    fun l => m * residue_index_1 K τ l, move, hg.mem, ((A.pl q).filtration_projection_properties _ 0).2.1, R.adapted_coordinate_data,
    fun _ => tagged_coordinate_size_and_weight hu _, field_tower_derivation_property_of_uniformity, parabolic_lie_automorphism_exp_of_nilpotent_ad, homogeneous_component_mem_move, fun z hz => (hoff z hz).2, hg.log_bound_of_prime_power_window hu hs,
    hg.discrete_residue_condition hu hs, hg.discrete_log_estimate hu hs, hg.residue_index_log_bound hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.prime_weight_point q m ω, ((A.pl q).filtration_projection_properties _ 0).2.1, hg.residue_valuation_comparison_1 hu hs ω hτ (h_loc_15143 ω hω),
      fun z hz h_arg_6936 => hg.log_prime_residue_bound hu hs ω z _ h_arg_6936 (hoff z hz).1⟩⟩

end ExplicitBounds_1.RationalUltrascale

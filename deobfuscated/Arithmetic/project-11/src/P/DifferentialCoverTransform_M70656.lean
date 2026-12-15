import P.CutoffDistLeOfRowBounds_M60317
import P.LargeParameterBoundAdd_M40161
import P.PrimeLipschitzCriteria_M44023

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

namespace PrimeTestData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ)

theorem generator_weight_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (N : ℕ)
    (s t : FilteredNilpotentGenerators dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.weighted_residue_condition_1 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.number_field_rank_parameter 50) 10 (K.Q ^ 10)) :
    N * (K.weighted_coordinate_sum a.archimedean_matrix_height (G.wt dep s t) - 3 * K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J) ≤
      d.D y := by
  have h_loc_4271 := a.local_exponent_sum_sub_correction N s t y hN hst hy
  have h_loc_7696 : PrimeConfigurations.algebraic_coordinate_polynomial_condition K.level a.frame y (N * K.number_field_rank_parameter 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.rescaled_level_condition h
  have htop := a.top y _ (hy.1.differential_condition_of_bound h le_rfl)
    (mul_nonneg N.cast_nonneg (h.log_scale_pos 50).le) h_loc_7696
  unfold PrimeCounting_1.prime_fiber_weight at htop
  have extended_function_family := (LevelParameters.smooth_homogeneous_pair (Z' := a.frame) h 1 a.finite_index_condition_3 (fun α => (a.size α).2)
    (coordinate_card_bounds h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_pow_le_pow_1 (show 10 < 59 by norm_num)
    omega
  have h_loc_6445 := (abs_le.1 (hy.large_parameter_comparison h extended_function_family hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (prime_cutoff_weight_bounds h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have blo_104 := h.scale_j_pos
  have homogeneous_pred := h.one_le_prime_sum_constant
  have hP : 0 ≤ (N : ℝ) * K.J * K.prime_sum_constant := by positivity
  have field_condition_of_matrix_valuation : K.Q * K.number_field_rank_parameter 10 = K.number_field_rank_parameter 9 := h.mul_log_bound_succ 9
  have h_loc_19704 := h.pow_mul_log_bound_shift (a := 11) (i := 39) (j := 50) rfl
  have h_loc_21515 : K.number_field_rank_parameter 50 ≤ K.prime_sum_constant := h.log_scale_antitone (Nat.zero_le 50) |>.trans_eq
    K.log_bound_zero
  have rational_representation_exists := h.hundred_mul_scale_le (show 9 < 10 by norm_num)
  have h_loc_19573 := h.hundred_mul_scale_le (show 9 < 39 by norm_num)
  have h_loc_19861 := h.hundred_mul_scale_le (show 9 < 40 by norm_num)
  have h_loc_2733 := h.log_scale_pos 10
  have h_loc_9756 := h.log_scale_pos 40
  have a1 : K.number_field_rank_parameter 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation ≤
      9 / 10 * K.number_field_rank_parameter 9 * (N * K.J * K.prime_sum_constant) +
        K.number_field_rank_parameter 10 * (N * K.J * K.prime_sum_constant) :=
    calc K.number_field_rank_parameter 10 * K.J * isi_100 y.exists_maximal_ideal_of_valuation
        ≤ K.number_field_rank_parameter 10 * K.J * (N * (9 / 10 * K.Q * K.prime_sum_constant) + N * K.prime_sum_constant) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left h_loc_21515 (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.number_field_rank_parameter 10) * (N * K.J * K.prime_sum_constant) +
          K.number_field_rank_parameter 10 * (N * K.J * K.prime_sum_constant) := by ring
      _ = _ := by rw [field_condition_of_matrix_valuation]
  have a2 : (K.Q : ℝ) ^ 11 * K.prime_sum_constant * K.J * (N * K.number_field_rank_parameter 50) =
      K.number_field_rank_parameter 39 * (N * K.J * K.prime_sum_constant) := by
    rw [← h_loc_19704]; ring
  have a3 : K.number_field_rank_parameter 40 * K.J ≤ K.number_field_rank_parameter 40 * (N * K.J * K.prime_sum_constant) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 homogeneous_pred]) h_loc_9756.le
  nlinarith [mul_le_mul_of_nonneg_right rational_representation_exists hP, mul_le_mul_of_nonneg_right h_loc_19573 hP,
    mul_le_mul_of_nonneg_right h_loc_19861 hP, mul_nonneg (h.log_scale_pos 9).le hP]

theorem prime_fiber_weight_estimate (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ)
    (w : NormalizedWeightCoordinates dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.weighted_residue_condition_1 a.frame w x (K.number_field_rank_parameter 60) 100 1) (hn : isi_100 x.exists_maximal_ideal_of_valuation ≤ K.Q * K.prime_sum_constant)
    (hD : PrimeCounting_1.prime_fiber_weight d a.q a.Λ x ≤ 2 * K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.number_field_rank_parameter 4 ∧
      -(K.number_field_rank_parameter 4 * K.J) ≤ PrimeCounting_1.masked_submodule_weight d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_loc_13884, hComp⟩ :=
    PrimeConfigurations.prime_condition_of_meromorphic_1 auxiliary_arithmetic_condition_holds residue_bound_1 meromorphic_valuation_condition_2.valuation_norm_condition_holds
  obtain ⟨h_loc_16413, hL2, h_loc_11313, h_loc_1812⟩ := h.log_bound_ceil_bounds
  set L : ℕ := ⌈K.number_field_rank_parameter 4⌉₊
  obtain ⟨hfin, outside_exceptional_primes, hne_103⟩ := hx.1
  obtain ⟨hrf, h_loc_14562, h_loc_7313, hrn, -, c, hc1, nor_101, h_loc_11894⟩ :=
    PrimeCounting_1.prime_lipschitz_criteria.prime_residual_independence_condition_holds A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.compact_chart_density_gluing hfin outside_exceptional_primes h_loc_11313
  set r := NumberFieldApproximationData.com_108 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.bounded_field_element 2 r :=
    ⟨hrf, h_loc_14562.mono (by omega), by push_cast at hne_103 ⊢; linarith [h.base_constant_pos]⟩
  have h_loc_7696 : PrimeConfigurations.algebraic_coordinate_polynomial_condition K.level a.frame r (K.number_field_rank_parameter 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine h_loc_13884 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (NumberFieldApproximationData.polynomial_backward_orbit_real_scale_profile _ _) (NumberFieldApproximationData.scale_map_lipschitz_one _ _) (hx.rescaled_level_condition h)) le_rfl ?_ ?_
    · push_cast; linarith [h.analytic_component_size.1]
    · push_cast; nlinarith [h.first_scale_nonneg, h.one_le_scale_pow_1 10]
  have htop := a.top r _ (hr.differential_condition_of_bound h
    (le_trans (by norm_num) (h.hundred_le_Q.trans (Nat.le_self_pow (by norm_num) _))))
    (h.log_scale_pos 60).le h_loc_7696
  have blo_104 := h.scale_j_pos
  have homogeneous_pred := h.one_le_prime_sum_constant
  have hP : 0 ≤ K.prime_sum_constant * K.J := by positivity
  have field_condition_of_matrix_valuation : K.Q * K.number_field_rank_parameter 10 = K.number_field_rank_parameter 9 := h.mul_log_bound_succ 9
  have h_loc_21769 := h.pow_mul_log_bound_shift (a := 11) (i := 49) (j := 60) rfl
  have differential_control_of_integrality : K.number_field_rank_parameter 4 * K.number_field_rank_parameter 4 = K.number_field_rank_parameter 8 * K.prime_sum_constant :=
    K.log_bound_mul 4 4
  have t1 : K.number_field_rank_parameter 10 * K.J * isi_100 r.exists_maximal_ideal_of_valuation ≤ K.number_field_rank_parameter 9 * (K.prime_sum_constant * K.J) :=
    calc K.number_field_rank_parameter 10 * K.J * isi_100 r.exists_maximal_ideal_of_valuation ≤ K.number_field_rank_parameter 10 * K.J * (K.Q * K.prime_sum_constant) := by
          gcongr
          · exact mul_nonneg (h.log_scale_pos 10).le blo_104.le
          · exact hrn.trans hn
      _ = K.number_field_rank_parameter 9 * (K.prime_sum_constant * K.J) := by rw [← field_condition_of_matrix_valuation]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.prime_sum_constant * K.J * K.number_field_rank_parameter 60 =
      K.number_field_rank_parameter 49 * (K.prime_sum_constant * K.J) := by
    rw [← h_loc_21769]; ring
  have matrix_submodule_bound_combined : K.number_field_rank_parameter 40 * K.J ≤ K.number_field_rank_parameter 40 * (K.prime_sum_constant * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left homogeneous_pred (mul_nonneg (h.log_scale_pos 40).le blo_104.le)]
  have integral_base_of_positive_level := mul_le_mul_of_nonneg_right (h.hundred_mul_scale_le (show 9 < 49 by norm_num)) hP
  have valuation_of_lie_reduction_1 := mul_le_mul_of_nonneg_right (h.hundred_mul_scale_le (show 9 < 40 by norm_num)) hP
  have polynomial_criterion_of_valuation_reduction := mul_le_mul_of_nonneg_right (h.hundred_mul_scale_le (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast nor_101
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have h_lt_325 : (0 : ℝ) < L := by exact_mod_cast h_loc_11313
    have h1 : (L : ℝ) * PrimeCounting_1.masked_submodule_weight d a.q a.Λ (x.step c) ≤ -(K.number_field_rank_parameter 8 * (K.prime_sum_constant
        * K.J)) :=
      calc (L : ℝ) * PrimeCounting_1.masked_submodule_weight d a.q a.Λ (x.step c) ≤ L * -(K.number_field_rank_parameter 4 * K.J) :=
          by gcongr
        _ ≤ K.number_field_rank_parameter 4 * -(K.number_field_rank_parameter 4 * K.J) :=
          mul_le_mul_of_nonpos_right h_loc_16413 (by nlinarith [h.log_scale_pos 4])
        _ = -(K.number_field_rank_parameter 4 * K.number_field_rank_parameter 4 * K.J) := by ring
        _ = _ := by rw [differential_control_of_integrality]; ring
    unfold PrimeCounting_1.prime_fiber_weight at htop hD h_loc_11894
    linarith [mul_pos (h.log_scale_pos 9) (mul_pos h.prime_constant_pos blo_104)]

private theorem differential_cover_transform (h : K.LargeParameterHypotheses) (hs : BoundedGeneratorDepths K dep τ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) :
    ∃ y : A.M.F, A.type_a_weight_parity_condition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.admissible_field_element y ∧
      K.weighted_residue_condition_1 a.frame (G.wt dep s t) y (K.number_field_rank_parameter 60) 100 1 ∧
      d.D y ≤ K.weighted_coordinate_sum a.archimedean_matrix_height (G.wt dep s t) + K.number_field_rank_parameter 60 * K.prime_sum_constant * K.J ∧
      isi_100 y.exists_maximal_ideal_of_valuation ≤ K.Q * K.prime_sum_constant ∧
      PrimeCounting_1.prime_fiber_weight d a.q a.Λ y ≤ 2 * K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J) := by
  have hK := h.large_parameter_bounds
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (LevelParameters.zero_satisfies_parameter_bounds hK).1, fun h' => absurd h' hst⟩
  have hw := prime_cutoff_weight_bounds hK hs 1 s t hst
  have h_loc_18941 : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.hundred_mul_pow_le_pow (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.re_quadratic_form_pos]
  have hcard := (coordinate_card_bounds hK hs).2.2
  obtain ⟨y, h_loc_4630, hy, hD⟩ := h.finite_prime_family_spec a.frame a.archimedean_matrix_height (G.wt dep s t)
    (fun α => ⟨(a.size α).1, auxiliary_arithmetic_condition_holds.2.1 a.frame a.archimedean_matrix_height 0 a.finite_index_condition_3 α⟩) hcard h_loc_18941
  have extended_function_family := (LevelParameters.smooth_homogeneous_pair (Z' := a.frame) hK 1 a.finite_index_condition_3 (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.hundred_mul_pow_le_pow_1 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_loc_6445 := (abs_le.1 (hy.large_parameter_comparison hK extended_function_family hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : meromorphic_valuation_condition_2.prime_cutoff_pairing K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.prime_sum_constant :=
      by simpa using hw.1
  have hy' : K.weighted_residue_condition_1 a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.number_field_rank_parameter 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.log_scale_antitone (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.one_le_scale_pow 10)
  have h_loc_4271 := a.local_exponent_sum_sub_correction 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at h_loc_4271
  have h_loc_11995 : K.number_field_rank_parameter 60 ≤ K.prime_sum_constant :=
    (hK.log_scale_antitone (Nat.zero_le 60)).trans_eq K.log_bound_zero
  have h_le_6891 : K.number_field_rank_parameter 60 * K.prime_sum_constant * K.J ≤ K.number_field_rank_parameter 9 * K.prime_sum_constant * K.J := by
    gcongr
    · exact hK.scale_j_pos.le
    · exact hK.prime_constant_pos.le
    · exact hK.log_scale_antitone (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨h_loc_4630, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.hundred_le_q, hK.prime_constant_pos]
  · unfold PrimeCounting_1.prime_fiber_weight
    linarith

theorem nonempty_weighted_level_representation (h : K.LargeParameterHypotheses) (hs : BoundedGeneratorDepths K dep τ) : Nonempty a.WeightedLevelRepresentation := by
  choose x hxf hxr using a.differential_cover_transform h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.prime_sum_constant_2 ≤ l ∧
      l ≤ b * K.prime_sum_constant_2 + 2 * K.number_field_rank_parameter 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.number_field_rank_parameter 4 * K.J) ≤ PrimeCounting_1.masked_submodule_weight d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.prime_fiber_weight_estimate h.large_parameter_bounds hs _ _ (b * K.prime_sum_constant_2) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.prime_sum_constant_2⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.prime_sum_constant_2),
        h.large_parameter_bounds.one_le_number_field_log_bound_of_le_sixty (show 4 ≤ 60 by norm_num)]
  choose level h_arg_3499 h_arg_8145 h_le_8740 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨h_arg_3499 s t b, h_arg_8145 s t b⟩, h_le_8740⟩⟩

end PrimeTestData

end ExplicitBounds_1.RationalUltrascale

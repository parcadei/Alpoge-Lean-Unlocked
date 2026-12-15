module

public import P.ExistsLogarithmicEstimateConstants_M28674
public import P.UltrascalePowerBoundsMono_M20950
public import P.MulRpowNegLe_M59125
public import P.ExistsUniformScaleConstants_M10664
public import P.GaloisProfileBaseChangeBound_M98304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem finite_entropy_of_filter_condition (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) (hF : ExtendedRiemannHypothesis_1.Filter.arithmetic_condition_1) :
    FiniteEntropy_1.finite_measure_bound_condition := by
  obtain ⟨h_arg_1804, C₁, hA⟩ := exists_uniform_scale_constants hH hT hF
  obtain ⟨h_arg_10854, C₃', h_arg_8041, hB⟩ := exists_logarithmic_estimate_constants hH
  refine ⟨max h_arg_1804 h_arg_10854, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ h_loc_4690 hcp
  obtain ⟨h_arg_2363, h_loc_19545, h_arg_14322⟩ := logarithmic_threshold_bounds hβ₀ h_loc_4690
  have h_lt_1188 : 0 < logarithmic_threshold_1 β₀ := by linarith
  obtain ⟨C, integral_finset, hA1⟩ := hA ce (le_of_max_le_left hce) (logarithmic_threshold_1 β₀) cp h_lt_1188 h_arg_14322 hcp
  have h_loc_16502 : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨CompatibleRealComplexCoordinates, projective_scalar_extension, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ h_loc_4690 h_loc_16502 (by linarith)
  obtain ⟨cm, commute_adjoin_of_commute_pow, h_loc_18941⟩ := sum_logarithmic_window_bound
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, CompatibleRealComplexCoordinates, by positivity, h_loc_16502, ?_⟩
  intro ϑ C' A'' cg theta_pos_1
  obtain ⟨A₁, h₁, hA₁, hh₁, submodule_independence⟩ := hB1 ϑ C' A'' cg theta_pos_1
  obtain ⟨A', h₀', h_arg_8613, hA2⟩ := hA1 ϑ A₁ theta_pos_1 hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left h_arg_8613, ?_⟩
  intro a
  obtain ⟨bound_mono_left, isa_101, complex_derivative_eq⟩ := hA2 a
  obtain ⟨integral_mem_local_ring, coordinate_transform, finite_module_eq⟩ := submodule_independence (a + 2 + |bound_mono_left|)
  refine ⟨integral_mem_local_ring, max isa_101 coordinate_transform, ?_⟩
  intro B
  obtain ⟨xA, matrix_differential_eq⟩ := complex_derivative_eq B
  obtain ⟨h_mem_1595, -, finsupp_identity⟩ := finite_module_eq B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (FiniteLogarithmicBounds.eventually_scale_lower_bounds (xA := xA) (h_mem_1595 := h_mem_1595) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) theta_pos_1 (lt_max_of_lt_left h_arg_8613 : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' h_le_1397 hmn hcard h_mem_156 h_arg_12918 hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, exh_100, h_arg_1231, hlo_151, h_le_1542, h_loc_22427, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_loc_9023 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_le_7318 : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_le_3190 : x ^ (-(a + 2 + |bound_mono_left|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg bound_mono_left])).trans hη₁
  have h_le_2958 : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans h_loc_22427
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le h_loc_4690 2
  have h_le_4393 : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (h_arg_1231.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_le_2128 : C ≤ n := h_le_1542.trans hn₁
  obtain ⟨hs1, det_eq_weight_two_minor, h_le_7763, h_le_1065⟩ := FiniteLogarithmicBounds.dyadic_ceiling_bounds (n := (n : ℝ)) (l := Real.log x) h_loc_6540 (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, det_eq_weight_two_minor, ?_⟩
  obtain ⟨hr1, h_arg_14446⟩ := FiniteLogarithmicBounds.floor_scaled_half_bounds hcp hn1 h_le_1397 hmn (h_arg_1231.trans hn₁)
  have rea_104 : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast h_arg_14446
  have h_le_2154 : 1 ≤ Real.log x := by linarith
  have h_le_2592 : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ h_le_2154 (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, h_le_7763]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, h_arg_2535, h_arg_3235, heqs, hseq, h_arg_4627, h_le_4083⟩ :=
    matrix_differential_eq x hxA η hη₁ h_loc_9023 n hn₁ hn₂ m h_le_1397 hmn Λ f e₀ _ hcard h_mem_156 h_arg_12918 hfm h_le_7763 h_le_1065 h_le_2592
  haveI : Nonempty (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := FiniteLogarithmicBounds.finite_family_card_bound (r := ⌊cp * m / 2⌋₊) hx2 hcard h_arg_2535 hmn hn1 hn₂
  have h_loc_12444 : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ h_le_2154 (show 1 ≤ 3 by norm_num)
  have h_loc_20143 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left h_loc_12444 hnpos.le, mul_le_mul_of_nonneg_right exh_100 hnpos.le, hseq, h_le_7763]
  have h_loc_24033 : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have h_loc_435 : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := h_loc_24033.trans h_le_1065
  obtain ⟨h_arg_10396, M', h_arg_765, hM', hNM, h2h, h_loc_21617, hW⟩ :=
    finsupp_identity x hxB η h_le_3190 h_le_7318 n hn₁ hn₂ ⌊cp * m / 2⌋₊ (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (root_enumeration_of_index (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 rea_104 hΦ hG' h_loc_20143 h_loc_435 h_arg_3235 h_arg_4627
  have h_le_5928 : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ h_loc_16502).1 (hlo_151.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, exists_finite_rational_representatives (logarithmic_threshold_1 β₀) ⌊cp * m / 2⌋₊ h_arg_10396, M', integer_scale_index η (logarithmic_threshold_1 β₀) ⌊cp * m / 2⌋₊ h_arg_10396,
    logarithmic_offset η (logarithmic_threshold_1 β₀), h_arg_765, hr1, rea_104, ?_, hM', hNM, fun t k => integer_scale_index_le _ _ _ _ t k,
    integer_scale_approximation_data hlt_103 h_lt_1188.le h_arg_14322, log_scale_nonneg hlt_103 h_arg_14322, abs_log_index_mul_mesh_le hlt_103 h_le_4393 h_lt_1188.le h_arg_14322,
    fun t k hk => shifted_index_bounds_of_nonzero hlt_103 h_lt_1188.le h_loc_19545 h_arg_14322 t k hk, ?_, h_loc_21617, ?_⟩
  · unfold exists_finite_rational_representatives
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := h_loc_18941 hβ₀ h_loc_4690 hlt_103 h_le_2958 h_le_5928 h2h
  intro w sc h E ρ o ε lo U δ hS h_loc_15877
  have hSA : FiniteEntropy_1.UltrascalePowerBounds ce isa_101 B x sc h := ultrascale_power_bounds_mono_1 hx1 (le_max_left _ _) hS
  have hSB : FiniteEntropy_1.UltrascalePowerBounds ce coordinate_transform B x sc h := ultrascale_power_bounds_mono_1 hx1 (le_max_right _ _) hS
  obtain ⟨h_loc_16624, polynomial_compatibility_6⟩ := hW w sc h hSB h_loc_15877
  refine ⟨h_loc_16624, ?_⟩
  intro h_loc_1940 h_loc_1323 hρ hlo hU hε ho hδ hL
  subst hlo
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_mem_894 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101 _
  have hL' := FiniteLogarithmicBounds.estimate_mono_parameters (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have h_le_8309 : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le h_loc_6540 (neg_le_neg (le_max_left _ _))
  have h_ne_zero_893 : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, h_loc_19040⟩ := h_le_4083 w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA h_loc_15877 h_loc_1940 h_loc_1323 hρ le_rfl (by linarith)
    (Real.rpow_nonneg adj_101 _) le_rfl (Real.rpow_nonneg hnpos.le _) h_le_8309 (Real.rpow_nonneg hx0.le _) h_ne_zero_893 hL'
  have h_le_7184 : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have h_le_2431 : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_loc_2496 : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := FiniteLogarithmicBounds.mul_rpow_neg_le h_loc_6540 h_le_2128 (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [h_loc_15877]]
  intro S h_loc_19040
  exact polynomial_compatibility_6 E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ h_loc_1940 h_loc_1323 le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) h_le_7184 h_le_2431 hζ h_loc_2496 h_loc_19040

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness

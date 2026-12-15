module
public import P.AdjointInvariantProjector_M93831
public import P.MulVecCoordinateNormLe_M48155
public import P.NumberFieldCoordinateConditions_M45875

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem eventually_masked_projector_bound (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, family_mass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.prime_pairing (Q j) (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (prime_incidence_weight Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (prime_incidence_weight Q A α) := by
  obtain ⟨c0, hc0⟩ := exists_masked_coefficient_threshold hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' h_loc_17531 hch
  have h_le_6229 : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have hlo_110 : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_le_6197 := hm.one_le_z
  have h_loc_2220 : (100 : ℝ) ≤ S := h_le_6197.trans hm.valuation_bound_of_transcendental_ratio
  have integral_polynomial_data_1 : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hlo_110).trans hm.pow_le_scale_1
  have h_loc_9582 : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) h_loc_2220 4).trans integral_polynomial_data_1
  have matrix_submodule_eq : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at h_loc_9582 ⊢; linarith
  have hr := hm.log_terms_le_fractional_powers
  simp only [FiniteMeasureScaleBounds, AdmissibleScale] at hr
  have h_mem_2083 : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_mem_2083
  have integral_base_eq : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have h_le_6150 : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have h_le_1693 : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := integral_polynomial_data_1
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt h_le_1693)
    have h_loc_24943 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 adj_101
    have h_loc_3903 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos h_loc_24943
      rw [Real.log_sqrt adj_101.le] at h1
      linarith
    have hss := Real.mul_self_sqrt adj_101.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left h_loc_3903 (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize h_arg_6372 : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← h_arg_6372]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1699 (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ primes_in_interval (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1),
        siegel_uniformization_1 (fun ω k => X k ω) →
        N * ∑ α ∈ A, family_mass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.prime_pairing P (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω P A X) :=
    fun A Ps hPs h_loc_18941 => hc0 c' h_le_6229 w hw sc g S z hm σ N a q Ω hfr J A Ps hPs h_loc_18941
  obtain ⟨m, Q, hlo_168, product_index_transfer⟩ := PrimeFamily.matrix_span_of_local_relations ch sc.T u z S q q' _ adj_101 integral_base_eq hu h_loc_17531
    hfr.measure_eq_1 hm.valuation_bound_of_transcendental_ratio h_le_6150 (fun E hE => sum_log_primes_sdiff_lower_bound matrix_submodule_eq E hE) hG
  have h_mem_608 : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => PrimeFamily.bounds_of_mem_primes_in_interval adj_101.le (hlo_168.mem j)
  have h_loc_2990 : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => integral_base_eq.trans (Real.log_le_log (by linarith) (h_mem_608 j).1)
  have h_loc_11846 := PrimeFamily.prime_prefix_scale_bound adj_101.le hu h_loc_17531 hfr.measure_eq_1 (by linarith)
    (fun j => (h_mem_608 j).2) hlo_168.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = PrimeFamily.pp Q j :=
    PrimeFamily.prod_lt_eq_prefix Q
  refine ⟨m, Q, fun j => PrimeFamily.prime_ratio_filter ch sc.T u q q' Q j, ?_, hlo_168.inj, h_mem_608, ?_,
    fun j => ?_, hlo_168.local_exponent_sum_sub_correction, ?_⟩
  · have := PrimeFamily.le_log_partial_prime_product Q h_loc_2990 m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (PrimeFamily.pp Q m) := by
      rw [PrimeFamily.prefix_product_end Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [PrimeFamily.prime_ratio_filter, Finset.mem_filter, hpp]
  · intro α hα
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have h_ne_zero_1227 : (0 : ℝ) < q' α := by exact_mod_cast h_loc_17531 α
    have hu0 : 0 < u := by linarith
    have h_monic_9 : ∃ j, ¬ ((PrimeFamily.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, product_index_transfer α hα⟩
    have hk : ¬ ((PrimeFamily.pp Q (Nat.find h_monic_9) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec h_monic_9
    have global_bound_of_local_estimates_1 : Nat.find h_monic_9 ≤ m := Nat.find_min' h_monic_9 (product_index_transfer α hα)
    have hlt : ∀ j < Nat.find h_monic_9, (PrimeFamily.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min h_monic_9 hj)
    have hanti : ∀ i j, i ≤ j → (PrimeFamily.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (PrimeFamily.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij h_le_4490 =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast PrimeFamily.prefix_product_mono Q hij) adj_101.le) h_ne_zero_1227.le) hu0.le) h_le_4490
    generalize Nat.find h_monic_9 = k at hk global_bound_of_local_estimates_1 hlt
    have height_bound_prod : prime_incidence_weight Q (fun j => PrimeFamily.prime_ratio_filter ch sc.T u q q' Q j) α =
        PrimeFamily.pp Q k := by
      unfold prime_incidence_weight PrimeFamily.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PrimeFamily.prime_ratio_filter, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [height_bound_prod]
    have hp0 : (0 : ℝ) < PrimeFamily.pp Q k := by exact_mod_cast PrimeFamily.prime_product_pos_1 Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with matrix_comparison_of_local_data | matrix_comparison_of_local_data
      · subst matrix_comparison_of_local_data
        simpa [PrimeFamily.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := PrimeFamily.pp_succ Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel matrix_comparison_of_local_data] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ PrimeFamily.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h_mem_608 _).2 hp1) h_ne_zero_1227.le) hu0.le) hF
    · push_neg at hk
      have exh_100 := Real.log_lt_log tan_101 hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 adj_101) h_ne_zero_1227).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 adj_101).ne' h_ne_zero_1227.ne', Real.log_mul hp0.ne' adj_101.ne', ← h_arg_6372,
        Real.log_pow] at exh_100
      have h_loc_22088 : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_le_1699)
      push_cast at exh_100
      linarith

end ExtendedRiemannHypothesis_1

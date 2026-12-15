import Mathlib
import P.ExistsRingModelOfGaloisRatFunc_M62231
import P.ValuationAbsoluteValueEstimate_M95225
import P.ExistsQuarticDuplicationMatrix_M02927

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialJacobian

open Metric Finset

noncomputable section

variable {n : ℕ}

def ResidueDerivationData (P : FinitePadicDifferentialData n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ matrix_point_compatibility, P.β u k₀ = w) ∧ Indep P (evaluation_pair_mem_relation S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def CubicSplittingHeightData (P : FinitePadicDifferentialData n) (S : Finset (Fin n)) (i k i' k' : Fin n) (Adj_101 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (Adj_101 : Set ℂ) ⊆ R ∧ (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ Adj_101, mobius_relation (binary_matrix_block 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block 0 (x u))) ∧ (i' = k' → ∀ u ∈ Adj_101, is_congruence_matrix (binary_matrix_block 1 (x u))) ∧
    (∀ u ∈ Adj_101, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ evaluation_pair_mem_relation S i k i' k', P.e s = 0) ∨ ∀ u ∈ Adj_101, u.im ≤ T)

theorem cubic_height_data_of_orbit_subset {P : FinitePadicDifferentialData n} {S : Finset (Fin n)} {i k i' k' : Fin n} {Adj_101 : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : CubicSplittingHeightData P S i k i' k' Adj_101 x T) {h_loc_24759 : Finset ℂ} (hs : h_loc_24759 ⊆ Adj_101) :
    CubicSplittingHeightData P S i k i' k' h_loc_24759 x T := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => abv_100 u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem cubic_splitting_height_estimate {P : FinitePadicDifferentialData n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ResidueDerivationData P S i k i' k' v1 v2) {Adj_101 : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : CubicSplittingHeightData P S i k i' k' Adj_101 x T) (z δ : ℕ) (hz2 : 2 ≤ z) (h_loc_18056 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : RationalShadowApproximation z δ (Adj_101 : Set ℂ) x) :
    ∃ Q : differential_index_type (z - 1) → (Fin 8 → ℕ) → MvPolynomial (evaluation_pair_mem_relation S i k i' k') ℂ,
      (∀ J' : differential_index_type (z - 1), ∃ α ∈ supported_multiindices J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : differential_index_type (z - 1), ∀ u ∈ Adj_101, ∑ α ∈ supported_multiindices J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : evaluation_pair_mem_relation S i k i' k' => P.β u s) (Q J' α) * pow_smul_mem_filtration (x u) α = 0 := by
  obtain ⟨hc, -, h_arg_5344, hv1, h_arg_8906, h_arg_7546, h_arg_6182, polynomial_span_condition_holds⟩ := hs
  obtain ⟨hR, first_period_eq, hM1, lie_103, hN1, -, -⟩ := h
  have H := fun J' : differential_index_type (z - 1) => EllipticFunctionArithmetic.H.valuation_absolute_value_estimate_1 n P S i k i' k' v1 v2 Adj_101 x z δ hc h_arg_5344 hv1 h_arg_8906
    h_arg_7546 h_arg_6182 polynomial_span_condition_holds (hR.trans subset_matrix_point_compatibility) first_period_eq hM1 lie_103 hN1 hz2 h_loc_18056 hδ hst J'.1 J'.2
  choose Q h_loc_3705 h_le_3344 h_loc_21546 using H
  exact ⟨Q, h_loc_3705, h_le_3344, h_loc_21546⟩

theorem differential_polynomial_relation_at_point (P : FinitePadicDifferentialData n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : differential_index_type 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : differential_index_type 1, ∑ α ∈ supported_multiindices J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * pow_smul_mem_filtration (x u) α = 0)
    (U : Set ℂ) (nonvanishing_on_closed_ball_of_frequently : AdmissiblePolynomialFamily (differential_coefficient_eval P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := nonvanishing_on_closed_ball_of_frequently
  funext eventually_eq_of_equal_invariants
  let a : differential_index_type 1 := ⟨{eventually_eq_of_equal_invariants}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have hei_109 : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have eva_108 : differential_coefficient_eval P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, differential_coefficient_eval P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb eva_108 => absurd (supported_multiindex_unique eventually_eq_of_equal_invariants d b hb α.1 α.2) eva_108)] at hr
  have hx : pow_smul_mem_filtration (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold pow_smul_mem_filtration at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, h_measurable_6⟩ := pow_eq_zero_iff'.1 hj
  have h_loc_15441 : j = eventually_eq_of_equal_invariants := by
    by_contra hne'
    have h_loc_17278 := α.2
    simp only [supported_multiindices, Finset.mem_filter] at h_loc_17278
    exact h_measurable_6 (h_loc_17278.2 j (by simp [a, hne']))
  subst h_loc_15441
  simpa using hxj

theorem exists_residue_derivation_bounds {P : FinitePadicDifferentialData n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ResidueDerivationData P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (Adj_101 : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → CubicSplittingHeightData P S i k i' k' Adj_101 x T → RationalShadowApproximation (w + 2) δ (Adj_101 : Set ℂ) x →
        (Adj_101.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨has_scaled_derivative_denominators, h_le_7157, hcov⟩ := exists_ring_model_of_galois_rat_func P (evaluation_pair_mem_relation S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨has_scaled_derivative_denominators * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T Adj_101 x hT h hst
    obtain ⟨Q, h_ne_zero_983, h_le_3407, h_loc_10945⟩ := cubic_splitting_height_estimate hs h 2 δ le_rfl (by norm_num) hδ hst
    have polynomial_relation_iff : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, h_le_1258, hW⟩ := hcov (2 - 1) Q h_le_3407 h_ne_zero_983 Adj_101 T (1 / 8) (1 / 8) h.1 polynomial_relation_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : Adj_101.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu h_loc_18684
          have h0 := differential_polynomial_relation_at_point P _ Q x u (fun J' => h_loc_10945 J' u hu) _ hc ⟨h_loc_18684, hu⟩
          have dif_105 := (h.2.1 u hu).1
          rw [h0] at dif_105
          simp [binary_matrix_block, Matrix.det_fin_two] at dif_105
        rw [hempty]
        norm_num
      · exact hc
    have hcard := card_le_mul_of_cover Adj_101 m W h_le_1258 3 hB
    have pol_110 : (1 : ℝ) ≤ T := by linarith
    have exh_100 : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have differential_control_of_integrality : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have h_loc_9582 : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, differential_control_of_integrality]
        apply Real.log_le_log (by positivity)
        have h_loc_16742 : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) polynomial_relation_iff 3
          norm_num at this
          linarith
        have h_loc_24111 : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [differential_control_of_integrality]; linarith)
      have := log_sq_le_rpow T (3 * ε) pol_110 (by positivity)
      nlinarith
    calc (Adj_101.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (has_scaled_derivative_denominators * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (has_scaled_derivative_denominators * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left exh_100 (mul_nonneg h_le_7157 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have exists_normalized_moment_derivative : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨h_loc_7310, h_le_5827, adjoint_relation_of_local_coordinates, h_arg_10912⟩ := EllipticFunctionArithmetic.H.elliptic_absolute_value_valuation (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε exists_normalized_moment_derivative hε
    have hD1 : 1 ≤ approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ precision_threshold ε := by
        unfold precision_threshold
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ exists_normalized_moment_derivative
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * precision_threshold ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold approximation_order approximation_threshold_1
      omega
    obtain ⟨C', h_arg_3175, h_mem_563⟩ := ih (by omega) (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨has_scaled_derivative_denominators, h_le_7157, hcov⟩ := exists_ring_model_of_galois_rat_func P (evaluation_pair_mem_relation S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have h_lt_1294 : 0 < min h_loc_7310 (1 / 2) := lt_min h_le_5827 (by norm_num)
    refine ⟨has_scaled_derivative_denominators * (4 / (min h_loc_7310 (1 / 2)) ^ 2) *
      ((2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max adjoint_relation_of_local_coordinates h_arg_3175) 2, ?_⟩
    intro T Adj_101 x hT h hst
    have adj_101 : adjoint_relation_of_local_coordinates ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have h_le_8034 : h_arg_3175 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have polynomial_relation_iff : 2 ≤ T := le_trans (le_max_right _ _) hT
    have h_loc_8922 : (2 : ℝ) ≤ T := by exact_mod_cast polynomial_relation_iff
    have h_loc_18580 : (0 : ℝ) < T := by linarith
    obtain ⟨Q, h_ne_zero_983, h_le_3407, h_loc_10945⟩ := cubic_splitting_height_estimate hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have h_loc_7013 := Real.rpow_pos_of_pos h_loc_18580 (-ε)
    have h_loc_14857 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min h_loc_7310 (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have h_loc_20398 : min h_loc_7310 (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right h_loc_7310 (1 / 2 : ℝ)
      nlinarith
    have hlt_103 : 0 < (T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos h_loc_18580 _
    have h_loc_23530 : (T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg h_loc_18580.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, h_le_1258, hW⟩ := hcov (w + 1 + 2 - 1) Q h_le_3407 h_ne_zero_983 Adj_101 T
      (min h_loc_7310 (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 h_loc_8922 hr0 h_loc_20398 hlt_103 h_loc_23530 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((Adj_101.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((Adj_101.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ Adj_101 := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := EllipticFunctionArithmetic.A.elliptic_finiteness _ _ (differential_coefficient_eval P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min h_loc_7310 (1 / 2) * (T : ℝ) ^ (-ε) / 2) (h_loc_7310 * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) h_loc_7013.le)
          le_rfl hUs hc
        obtain ⟨t, ch, h_loc_8932⟩ := (admissible_family_iff_exists_parameters _ _ _ _).1 hc'
        have hrel : indexed_monomial_sum_vanishes_on (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (differential_coefficient_eval P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((Adj_101.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ Adj_101 := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (supported_multiindices J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : evaluation_pair_mem_relation S i k i' k' => P.β u s) (Q J' α) *
              pow_smul_mem_filtration (x u) α)).trans (h_loc_10945 J' u hu')
        have hxb : ∀ u ∈ ((Adj_101.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have h_loc_18310 := h_arg_10912 (w + 1 + 2) x T _ (differential_coefficient_eval P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => card_indexed_data_le_antidiagonal J'.1 _) adj_101 hxb hrel h_loc_8932
        have h_loc_22044 := h_mem_563 T (Adj_101.filter (fun u => u ∈ W j)) x h_le_8034
          (cubic_height_data_of_orbit_subset h (Finset.filter_subset _ _)) h_loc_18310
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := h_loc_22044
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := card_le_mul_of_cover Adj_101 m W h_le_1258 _ hB
    have hte := Real.rpow_pos_of_pos h_loc_18580 ε
    have rea_104 : (min h_loc_7310 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min h_loc_7310 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg h_loc_18580.le ε
      have height_pair_one : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul h_loc_18580.le, Real.rpow_two]
      rw [ht, height_pair_one]
      have h1 : min h_loc_7310 (1 / 2) ≠ 0 := h_lt_1294.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have exh_100 : Real.log (T / (T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div h_loc_18580.ne' hlt_103.ne', Real.log_rpow h_loc_18580]
      ring
    have hls := log_sq_le_rpow T ε (by linarith) hε
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add h_loc_18580, ← Real.rpow_add h_loc_18580]
      congr 1
      push_cast
      ring
    have h_ne_zero_861 : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (Adj_101.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (has_scaled_derivative_denominators * (min h_loc_7310 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm h_ne_zero_861
      _ = has_scaled_derivative_denominators * (4 / (min h_loc_7310 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [rea_104, exh_100]; ring
      _ ≤ has_scaled_derivative_denominators * (4 / (min h_loc_7310 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ h_ne_zero_861
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg h_le_7157 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (has_scaled_derivative_denominators * (4 / (min h_loc_7310 (1 / 2)) ^ 2) *
            ((2 * (approximation_order (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]

end

end EllipticFunctionArithmetic.H.PolynomialJacobian

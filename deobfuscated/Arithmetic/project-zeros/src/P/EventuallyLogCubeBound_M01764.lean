module
public import P.ExistsNonnegUniformBound_M14122
public import P.IntegerScaleCutoff_M33881
public import P.WtNonneg_M71579

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem eventual_intermediate_range_estimate : ∀ (h_loc_12850 δ ϑ β₀ B : ℝ), 0 < δ → 0 < ϑ → 0 < β₀ → β₀ ≤ 1 / 100 →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (T h : ℝ) (q : ℕ) (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (e₀ adjoin_complex_parameters : ℕ) (E : ℝ),
      100 ≤ T → Real.log T ≤ B * Real.log x → 0 < h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      r ≤ n → 1 ≤ N → 1 ≤ M' → (∀ t k, g t k ≤ r) →
      (∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) →
      x ^ 2 ≤ Real.log q → (2 : ℝ) ^ adjoin_complex_parameters ≤ 2 * q * T ^ 10 → E ≤ h_loc_12850 * n ^ 2 * Real.log n + h_loc_12850 →
      weighted_count_estimate (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E + h ≤
        h * (∑ α : Fin N × Fin n × Fin M',
            RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0 (integer_scale_cutoff β₀ η)) * Real.log q +
          (N * n * M' : ℕ) * h * n ^ 2 * ((2 * max h_loc_12850 0 + 2) * Real.log n + δ * Real.log x) := by
  intro h_loc_12850 δ ϑ β₀ B hδ theta_pos_1 h_ne_zero_1056 h_le_1699
  have hK0 : 0 ≤ max h_loc_12850 0 := le_max_right _ _
  have h_loc_19980 : 0 ≤ max B 0 := le_max_right _ _
  have hX : 0 ≤ (66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ := div_nonneg (by linarith) hδ.le
  refine ⟨max (Real.exp 1) (((66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ + 1) ^ (1 / ϑ)), ?_⟩
  intro x hx η hη h_le_3447 n hn1 hn2 T h q r N M' g k₀ e₀ adjoin_complex_parameters E hT h_loc_17789 hh matrix_comparison_of_local_data h_loc_21423 hrn hN hM hg hw hq h_mem_2178 hE
  have hx1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have h_le_2154 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hxpos]; exact hx1
  have h_le_1542 : (66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ + 1 ≤ (n : ℝ) := by
    have h1 : ((66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ + 1) ^ (1 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
    calc (66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ + 1
        = (((66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ + 1) ^ (1 / ϑ)) ^ ϑ := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel theta_pos_1.ne', Real.rpow_one]
      _ ≤ x ^ ϑ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 theta_pos_1.le
      _ ≤ n := hn1
  have h_loc_6540 : (1 : ℝ) ≤ n := by linarith
  have h_le_1979 : 66 * max B 0 + 4 * max h_loc_12850 0 + 2 ≤ δ * n := by
    have := (div_le_iff₀ hδ).mp (by linarith : (66 * max B 0 + 4 * max h_loc_12850 0 + 2) / δ ≤ n)
    linarith
  have h_ne_zero_849 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h_lt_1202 : 0 ≤ Real.log q := le_trans (sq_nonneg x) hq
  have hln : 0 ≤ Real.log n := Real.log_nonneg h_loc_6540
  have h_mem_1226 : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso
      have h2 : x ^ 2 ≤ 0 := by simpa [h0] using hq
      nlinarith
    · exact_mod_cast h0
  have h_le_1629 : (adjoin_complex_parameters : ℝ) * Real.log 2 ≤ Real.log q + 11 * Real.log T := by
    have h1 : Real.log ((2 : ℝ) ^ adjoin_complex_parameters) ≤ Real.log (2 * q * T ^ 10) := Real.log_le_log (by positivity) h_mem_2178
    rw [Real.log_pow, Real.log_mul (mul_pos two_pos h_mem_1226).ne' (pow_pos (by linarith) 10).ne',
      Real.log_mul two_ne_zero h_mem_1226.ne', Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    push_cast at h1
    linarith
  have h_le_401 : 0 ≤ (adjoin_complex_parameters : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hc0 : 0 ≤ Real.log q + 11 * Real.log T := by linarith
  have h_loc_19611 : (0 : ℝ) ≤ k₀ := by exact_mod_cast matrix_comparison_of_local_data
  have h_le_5400 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h_le_1659 : 0 < h * Real.exp (-(k₀ * η)) := mul_pos hh (Real.exp_pos _)
  have h_le_473 : h * Real.exp (-(k₀ * η)) ≤ h := mul_le_of_le_one_right hh.le h_le_5400
  have adj_101 : 0 ≤ integer_scale_cutoff β₀ η := Int.ceil_nonneg (div_nonneg h_ne_zero_1056.le hη.le)
  have h_le_209 : (integer_scale_cutoff β₀ η : ℝ) * η ≤ 1 := by
    have h2 : (integer_scale_cutoff β₀ η : ℝ) < β₀ / η + 1 := Int.ceil_lt_add_one (β₀ / η)
    have h3 : (integer_scale_cutoff β₀ η : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h2 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h3
    linarith
  have h_mem_2331 : ∑ k ∈ Finset.Ico (0 : ℤ) (integer_scale_cutoff β₀ η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 3 := by
    obtain ⟨T', hT'⟩ := Int.eq_ofNat_of_zero_le adj_101
    have h_loc_14156 : (T' : ℝ) * η ≤ 1 := by rw [hT'] at h_le_209; exact_mod_cast h_le_209
    rw [hT', MeasuredFiniteSets.sum_exp_sub_telescope]
    have := Real.exp_le_exp.mpr h_loc_14156
    have := Real.exp_one_lt_d9
    linarith
  have h_loc_11357 : ∀ (t : Fin N) (j : ℕ),
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t (k + k₀) - j) η n 0 (integer_scale_cutoff β₀ η) ≤ 3 * n := by
    intro t j
    rw [MeasuredFiniteSets.interval_sum_eq_exp_sum _ _ _ _ _ (fun k => by have := hg t (k + k₀); omega)]
    calc _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) (integer_scale_cutoff β₀ η), (n : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_right _ (MeasuredFiniteSets.exp_succ_sub_exp_nonneg hη.le k)
          have := hg t (k + k₀)
          exact_mod_cast (by omega : g t (k + k₀) - j ≤ n)
      _ = n * ∑ k ∈ Finset.Ico (0 : ℤ) (integer_scale_cutoff β₀ η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
          rw [Finset.mul_sum]
      _ ≤ n * 3 := mul_le_mul_of_nonneg_left h_mem_2331 (by linarith)
      _ = 3 * n := by ring
  have hinner : ∀ (t : Fin N) (u : Fin M'),
      ∑ s : Fin (r + 1), h * Real.exp (-(k₀ * η)) *
          (RootEnumerationCertificate.wt (indexed_root_certificate r (fun α : Fin N × Fin M' => g α.1) ((t, u), s)) η r 0 (integer_scale η) *
            (level_sequence e₀ adjoin_complex_parameters s : ℝ) * Real.log 2) ≤
        ∑ j : Fin n, h * RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t (k + k₀) - j) η n 0 (integer_scale_cutoff β₀ η) *
            (Real.log q + 11 * Real.log T) := by
    intro t u
    have hL := Fin.sum_univ_eq_sum_range (fun s : ℕ => h * Real.exp (-(k₀ * η)) *
          (RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t k + s - r) η r 0 (integer_scale η) * (level_sequence e₀ adjoin_complex_parameters s : ℝ) * Real.log 2)) (r + 1)
    have hR := Fin.sum_univ_eq_sum_range (fun j : ℕ => h * RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t (k + k₀) - j) η n 0
          (integer_scale_cutoff β₀ η) * (Real.log q + 11 * Real.log T)) n
    refine le_trans (le_of_eq hL) (le_trans ?_ (le_of_eq hR.symm))
    apply MeasuredFiniteSets.sum_range_le_sum_range hrn
    · have hz : RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t k + 0 - r) η r 0 (integer_scale η) = 0 := by
        rw [MeasuredFiniteSets.interval_sum_eq_exp_sum _ _ _ _ _ (fun k => by have := hg t k; omega)]
        exact Finset.sum_eq_zero fun k _ => by
          have := hg t k
          rw [show g t k + 0 - r = 0 by omega]
          simp
      show h * Real.exp (-(k₀ * η)) *
          (RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t k + 0 - r) η r 0 (integer_scale η) * (level_sequence e₀ adjoin_complex_parameters 0 : ℝ) * Real.log 2) ≤ 0
      rw [hz]
      simp
    · intro s hs1 hsr
      show h * Real.exp (-(k₀ * η)) *
          (RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t k + s - r) η r 0 (integer_scale η) * (level_sequence e₀ adjoin_complex_parameters s : ℝ) * Real.log 2) ≤
        h * RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g t (k + k₀) - (r - s)) η n 0 (integer_scale_cutoff β₀ η) *
          (Real.log q + 11 * Real.log T)
      have hls : level_sequence e₀ adjoin_complex_parameters s = adjoin_complex_parameters := by
        unfold level_sequence
        exact if_neg (by omega)
      rw [hls, MeasuredFiniteSets.interval_sum_eq_exp_sum _ _ _ _ _ (fun k => by have := hg t k; omega),
        MeasuredFiniteSets.interval_sum_eq_exp_sum _ _ _ _ _ (fun k => by have := hg t (k + k₀); omega)]
      have h_loc_20222 := MeasuredFiniteSets.weighted_exp_sum_bound (fun k => g t k + s - r) hη hh k₀ 0 (integer_scale η) (β₀ := β₀)
        (fun k hk => by
          have hk' : g t k + s - r ≠ 0 := hk
          exact hw t k (by omega))
      have h_loc_4634 : ∑ k ∈ Finset.Ico 0 (integer_scale_cutoff β₀ η),
            ((g t (k + k₀) + s - r : ℕ) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
          ∑ k ∈ Finset.Ico 0 (integer_scale_cutoff β₀ η),
            ((g t (k + k₀) - (r - s) : ℕ) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_congr rfl fun k _ => by rw [show g t (k + k₀) + s - r = g t (k + k₀) - (r - s) by omega]
      rw [h_loc_4634] at h_loc_20222
      exact MeasuredFiniteSets.mul_error_le_mul_bound h_loc_20222 hh.le
        (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (MeasuredFiniteSets.exp_succ_sub_exp_nonneg hη.le k)) h_le_401 h_le_1629
    · intro j
      exact mul_nonneg (mul_nonneg hh.le (MeasuredFiniteSets.wt_nonneg _ hη.le _ _ _)) hc0
  have h_loc_3471 : h * Real.exp (-(k₀ * η)) * ∑ α : (Fin N × Fin M') × Fin (r + 1),
        RootEnumerationCertificate.wt (indexed_root_certificate r (fun α : Fin N × Fin M' => g α.1) α) η r 0 (integer_scale η) * (level_sequence e₀ adjoin_complex_parameters α.2 : ℝ) *
          Real.log 2 ≤
      h * (∑ α : Fin N × Fin n × Fin M', RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0
          (integer_scale_cutoff β₀ η)) * (Real.log q + 11 * Real.log T) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun t _ => ?_
    refine le_trans (Finset.sum_le_sum fun u _ => hinner t u) (le_of_eq ?_)
    exact Finset.sum_comm
  have h_ne_zero_699 : 0 ≤ ∑ α : Fin N × Fin n × Fin M', RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (integer_scale_cutoff β₀ η) :=
    Finset.sum_nonneg fun α _ => MeasuredFiniteSets.wt_nonneg _ hη.le _ _ _
  have h_le_5096 : ∑ α : Fin N × Fin n × Fin M', RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (integer_scale_cutoff β₀ η) ≤ ((N * n * M' : ℕ) : ℝ) * (3 * n) := by
    calc _ ≤ ∑ α : Fin N × Fin n × Fin M', (3 * n : ℝ) := Finset.sum_le_sum fun α _ => h_loc_11357 α.1 α.2.1
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hcard : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 2 * ((N * n * M' : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h_le_810 : 1 ≤ n := by exact_mod_cast h_loc_6540
    have : N * M' * (r + 1) ≤ 2 * (N * n * M') := by
      calc N * M' * (r + 1) ≤ N * M' * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (N * n * M') := by ring
    exact_mod_cast this
  have h_loc_16582 : max E 0 ≤ max h_loc_12850 0 * ((n : ℝ) ^ 2 * Real.log n + 1) := by
    have hnl : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hln
    have h1 : h_loc_12850 * n ^ 2 * Real.log n + h_loc_12850 ≤ max h_loc_12850 0 * ((n : ℝ) ^ 2 * Real.log n + 1) := by
      have hk : h_loc_12850 ≤ max h_loc_12850 0 := le_max_left _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hnl]
    exact max_le (by linarith) (mul_nonneg hK0 (by linarith))
  have h_loc_20201 : h * Real.exp (-(k₀ * η)) * (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * E ≤
      h * (2 * ((N * n * M' : ℕ) : ℝ)) * (max h_loc_12850 0 * ((n : ℝ) ^ 2 * Real.log n + 1)) := by
    have h_le_6229 : (0 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := Nat.cast_nonneg _
    calc _ ≤ h * Real.exp (-(k₀ * η)) * (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * max E 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg h_le_1659.le h_le_6229)
      _ ≤ h * (2 * ((N * n * M' : ℕ) : ℝ)) * max E 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_le_473 hcard h_le_6229 hh.le) (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_16582 (mul_nonneg hh.le (by positivity))
  have hP1 : (1 : ℝ) ≤ ((N * n * M' : ℕ) : ℝ) := by
    have h_le_810 : 1 ≤ n := by exact_mod_cast h_loc_6540
    have : 1 ≤ N * n * M' := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h_loc_19016 : 33 * max B 0 * (n * Real.log x) + 2 * max h_loc_12850 0 + 1 ≤ δ * n * (n * Real.log x) := by
    have hu : 1 ≤ (n : ℝ) * Real.log x := one_le_mul_of_one_le_of_one_le h_loc_6540 h_le_2154
    have ha := mul_le_mul_of_nonneg_right h_le_1979 (by linarith : (0 : ℝ) ≤ n * Real.log x)
    have hb := mul_nonneg h_loc_19980 (by linarith : (0 : ℝ) ≤ n * Real.log x)
    have hc := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 4 * max h_loc_12850 0 + 2)
    linarith
  have h_le_8599 : (∑ α : Fin N × Fin n × Fin M', RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (integer_scale_cutoff β₀ η)) * Real.log T ≤ ((N * n * M' : ℕ) : ℝ) * (3 * n) * (max B 0 * Real.log x) := by
    have hB1 : B * Real.log x ≤ max B 0 * Real.log x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    calc _ ≤ (∑ α : Fin N × Fin n × Fin M', RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0
          (integer_scale_cutoff β₀ η)) * (max B 0 * Real.log x) := mul_le_mul_of_nonneg_left (h_loc_17789.trans hB1) h_ne_zero_699
      _ ≤ _ := mul_le_mul_of_nonneg_right h_le_5096 (mul_nonneg h_loc_19980 (by linarith))
  have hQ : 11 * ((∑ α : Fin N × Fin n × Fin M', RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (integer_scale_cutoff β₀ η)) * Real.log T) + 2 * ((N * n * M' : ℕ) : ℝ) * (max h_loc_12850 0 * ((n : ℝ) ^ 2 * Real.log n + 1)) + 1 ≤
      ((N * n * M' : ℕ) : ℝ) * n ^ 2 * ((2 * max h_loc_12850 0 + 2) * Real.log n + δ * Real.log x) := by
    have hP0 : (0 : ℝ) ≤ ((N * n * M' : ℕ) : ℝ) := by linarith
    have ha := mul_le_mul_of_nonneg_left h_loc_19016 hP0
    have hb := mul_nonneg hP0 (mul_nonneg (sq_nonneg (n : ℝ)) hln)
    have hc := mul_le_mul_of_nonneg_left h_le_8599 (by norm_num : (0 : ℝ) ≤ 11)
    have hd := mul_nonneg hP0 hK0
    linarith
  unfold weighted_count_estimate
  linarith [mul_le_mul_of_nonneg_left hQ hh.le]

theorem shifted_family_conditions (β₀ η : ℝ) (n r N : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (hr : r ≤ n)
    (hg : ∀ t k, g t k ≤ r) (hw : ∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) :
    (∀ t, integer_count_condition β₀ η n fun k => g t (k + k₀)) ∧
      weighted_multiplicity_sum_1 β₀ η (fun t k => g t (k + k₀)) =
        η * ∑ k ∈ Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉), (∑ t, (g t k : ℝ)) / N := by
  refine ⟨fun t => ⟨fun k => (hg t _).trans hr, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hw t (k + k₀) hk
    refine ⟨by simpa using h1, ?_⟩
    have : ((k + k₀ : ℤ) : ℝ) - k₀ = k := by push_cast; ring
    simpa [this] using h2
  · unfold weighted_multiplicity_sum_1 integer_scale_cutoff
    congr 1
    have : Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉) = (Finset.Ico 0 ⌈β₀ / η⌉).map (addRightEmbedding k₀) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, addRightEmbedding_apply]
      constructor
      · intro hk; exact ⟨k - k₀, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
    rw [this, Finset.sum_map]
    rfl

theorem eventually_log_cube_bound : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 * n * Real.log x ^ 3 ≤ x ^ 2 := by
  refine ⟨(54 : ℝ) ^ (20 : ℝ), fun x hx n hn => ?_⟩
  have h_loc_16838 : (1 : ℝ) ≤ (54 : ℝ) ^ (20 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hx1 : 1 ≤ x := h_loc_16838.trans hx
  have hx0 : 0 < x := by linarith
  have hlo_200 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl : Real.log x ≤ x ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hx0.le (by norm_num)
  have hc : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h_loc_12444 : Real.log x ^ 3 ≤ 27 * x := by
    calc Real.log x ^ 3 ≤ (x ^ (1 / 3 : ℝ) / (1 / 3)) ^ 3 := pow_le_pow_left₀ hlo_200 hl 3
      _ = 27 * (x ^ (1 / 3 : ℝ)) ^ 3 := by ring
      _ = 27 * x := by rw [hc]
  have h_le_6587 : (54 : ℝ) ≤ x ^ (0.05 : ℝ) := by
    have h5 : ((54 : ℝ) ^ (20 : ℝ)) ^ (0.05 : ℝ) = 54 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h5]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hx (by norm_num)
  have hp : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  calc 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x ^ (0.95 : ℝ) * (27 * x) :=
        mul_le_mul (by linarith) h_loc_12444 (pow_nonneg hlo_200 3) (by linarith)
    _ = 54 * (x ^ (0.95 : ℝ) * x) := by ring
    _ ≤ x ^ (0.05 : ℝ) * (x ^ (0.95 : ℝ) * x) := mul_le_mul_of_nonneg_right h_le_6587 (mul_nonneg hp hx0.le)
    _ = x ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hx0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
      ring

end ExtendedRiemannHypothesis_1.FiniteEntropy_1


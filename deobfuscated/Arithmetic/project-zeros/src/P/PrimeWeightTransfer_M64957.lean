module

public import P.InvariantPairEstimate_M07945
public import P.FiniteWeightedFiberBound_M01786
public import P.UniformizationCoord_M01095
public import P.FinsetSumMemCone_M24116
public import P.WeightedFiberEstimateOfEntropy_M61922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem power_series_lift_zero_4 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : exists_unique_power_series_lift (0 : R) Z = Z := by
  have h : scalar_step_matrix r (0 : R) = 1 := by
    ext i l
    simp only [scalar_step_matrix, Matrix.one_apply]
    by_cases intermediate_valuation_condition_holds_2 : i = l
    · subst intermediate_valuation_condition_holds_2; simp
    · simp only [intermediate_valuation_condition_holds_2, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne intermediate_valuation_condition_holds_2) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [exists_unique_power_series_lift, h, Matrix.one_mulVec]

private theorem marked_fiber_relation (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, nonnegative_function_family_bound n (a' α)) {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    (w.core P).exi_102 (marked_fiber_observable P n (fun φ l => a' (φ, l)) E (some 0)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P n (a' α) (fun o => E o α) := by
  simp only [FlatUltrafilterModel.con_100, h7, marked_fiber_observable, optional_residue_weight, theta_signed_value, Int.cast_zero, power_series_lift_zero_4, com_125.Cone.homogeneous_mem_span_of_degree_gt, dite_true]
  rw [← Core.map_finset_sum_2]
  congr 1
  have h_loc_10509 := uniformization_coord (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (joint_observable_of_uniformization (E := fun α o => E o α) hE)
    (x := fun α => sum_filtration_increments (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).preserved_under_nonneg_shift _ (h_loc_10509 α),
      (com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)⟩
  rw [← Finset.univ_product_univ, com_125.Cone.LocalResidueMeasures.sum_character_product hK _ _ hmem]

private theorem parameter_scale_bound {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (h_loc_213 : k ≤ G) (adj_101 : 0 ≤ T)
    (hle_120 : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (h_lt_325 : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have hne_106 : 0 ≤ G := by linarith
  have lie_103 : 0 ≤ N' := by linarith
  have h_loc_18399 : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have integral_polynomial_data_1 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul h_loc_18399 (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have polynomial_relation_iff : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101 hle_120 2
  have matrix_submodule_data_1 : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have differential_eq : G ≤ G ^ 2 := by nlinarith
  have hlo_121 : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have h_ne_zero_173 : 0 ≤ H := by rw [hH]; positivity
  have h_le_5746 : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right h_loc_18399 hne_106
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (hlo_121 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans h_loc_213) (by linarith) (by positivity) hne_106
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans h_loc_213) h_le_5746 h_ne_zero_173 hne_106
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have size_le_theta_pow : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ lie_103 h_loc_18399 3
    have combined_bound_eq : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ adj_101 hle_120 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem prime_weight_transfer {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, nonnegative_function_family_bound sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.InvariantPairApproximation sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Full_1.siegel_scale_estimate sc (sc.τ / sc.T) (Inv_100.smul c' (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100))
      (fun P E => c' • marked_fiber_observable P sc.n (fun φ l => a' (φ, l)) E (some 0)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
    FiniteIndexData.cartier_image_condition (Inv_100.smul c' (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨h_loc_434, -, h_loc_6344⟩ := aev_102
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  have matrix_comparison_of_local_data : 0 ≤ k := Real.rpow_nonneg adj_101.le _
  have h_mem_1604 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_22210 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_le_7234 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_loc_434 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_loc_434
  have val_151 : 1 ≤ k := le_trans (by norm_num) h_le_7234
  have h_mem_1543 : k ≤ sc.T := by rw [h_mem_1604]; exact le_self_pow₀ val_151 (by norm_num)
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_213 : k ≤ sc.G := h_mem_1543.trans hle_120
  have h_le_50 : (100 : ℝ) ≤ sc.G := sc.hundred_le_thirtieth_power.trans hle_120
  have hne_106 : 0 < sc.G := by linarith
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith
  have h_le_6416 : 50 * k ^ 11 ≤ sc.T := by
    rw [h_mem_1604]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ val_151 (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have h_loc_23 : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.ramification_index_pos
  have h_mem_399 : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg adj_101.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_loc_6344
    rw [hu, div_pow, one_pow, one_div]
    exact h_loc_6344.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h_le_6416 hu0.le
    linarith
  have h_le_1227 : k ≤ k ^ 11 := le_self_pow₀ val_151 (by norm_num)
  have h_le_9 : 50 * k * u ≤ 1 := by nlinarith
  have valuation_condition_of_analytic_hypotheses : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ val_151 (by norm_num)
  have h_le_7249 : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have hlo_101 : (k ^ 10)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← h_loc_22210, ← Real.rpow_neg adj_101.le]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_1535 : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have h_loc_10401 : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) h_loc_10401]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_loc_22791
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have h_lt_325 : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨h_loc_19003, h_loc_1383, h_loc_5564⟩ := parameter_scale_bound h_le_50 h_loc_213 adj_101.le hle_120 hc' hN1 hN2 hS hL h_lt_325 hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.bound_trans_eq
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine h_loc_5564.trans (pow_le_pow_left₀ hne_106.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := h_mem_399.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this hne_106.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : characteristic_locus → Φ × Fin (r + 1) → ZMod q₀, siegel_uniformization_1 X →
      w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.hol_101 u fun P => dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J' α).Y fun o => X o α))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α => uniformization_coord (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.WeightedFiberEstimate ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => FlatUltrafilterModel.WeightedFiberEstimate.mono (w := w) ((J' α).approx _ (h_loc_2770 α)) le_rfl le_rfl h_mem_399
    obtain ⟨h_loc_15843, h_loc_189⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (h_loc_2770 α)) hx
      (fun _ _ => le_rfl) continuous_matrix_eq hne_106.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at h_loc_15843 h_loc_189
    rw [← hH] at h_loc_15843
    exact ⟨h_loc_15843, h_loc_189⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α => uniformization_coord (E := fun α o => X o α) hX α
    obtain ⟨-, h_loc_189⟩ := key X hX
    have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound fun o => X o α) →
        dist (w.A.map_105 P ((J' α).Y fun o => X o α)) (w.con_100 P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (h_loc_2770 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_loc_15201
    have h_loc_15795 : (N : ℝ) ≤ k := hnm
    have h_loc_13512 : (N : ℝ) * sc.e + u ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
      refine le_trans ?_ (h_le_1535.trans hlo_101)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_loc_15795 h_mem_399 he0.le matrix_comparison_of_local_data
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 matrix_comparison_of_local_data
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le val_151
      linarith
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_loc_15201 h_loc_189) h_loc_13512 ?_
    rintro P hP ⟨hn, hm⟩ E hE h_loc_16937
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_loc_10509 := uniformization_coord (E := fun α o => E o α) hE
    change dist (w.A.map_105 P (c' • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).exi_102 (c' • marked_fiber_observable P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Core.map_nnreal_smul, marked_fiber_relation P h7 sc.n hst' hE, MetricCone.dist_smul_smul]
    have hd : dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J' α).Y fun o => X o α))
        (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.map_105 P ((J' α).Y fun o => X o α)) (w.con_100 P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨h_loc_10509 α, (h_loc_16937 α).trans (div_le_self sc.tau_pos.le pol_110)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_loc_15795 h_mem_399 he0.le matrix_comparison_of_local_data
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right h_le_9 hu0.le
          _ = u := one_mul u
      have abv_100 : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg matrix_comparison_of_local_data
      _ = 2 * k * u := by ring
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := h_le_1535.trans hlo_101
  · intro X hX
    obtain ⟨h_loc_15843, -⟩ := key X hX
    have h := FlatUltrafilterModel.WeightedFiberEstimate.smul w h_loc_15843 c'
    change w.WeightedFiberEstimate (c' • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono (w := w) h h_loc_19003 h_loc_1383 ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

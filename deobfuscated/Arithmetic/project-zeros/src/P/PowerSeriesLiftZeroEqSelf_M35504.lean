module

public import P.UniformScaleEstimate_M87392
public import P.FiniteWeightedFiberBound_M01786
public import P.UniformizationCoord_M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem power_series_lift_zero_eq_self {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) :
    exists_unique_power_series_lift ((0 : ℤ) : R) Z = Z := by
  have h : scalar_step_matrix r (0 : R) = 1 := by
    ext i l
    simp only [scalar_step_matrix, Matrix.one_apply]
    by_cases intermediate_valuation_condition_holds_2 : i = l
    · subst intermediate_valuation_condition_holds_2; simp
    · simp only [intermediate_valuation_condition_holds_2, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne intermediate_valuation_condition_holds_2) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [Int.cast_zero, exists_unique_power_series_lift, h, Matrix.one_mulVec]

private theorem prime_power_uniformization_estimate (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : SignOrderData m) (ha : ∀ α : NormalizedWeightCoordinates κ m, nonnegative_function_family_bound n (a α.2)) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o α => E α o) :
    (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n a (fun o i => E (k, i) o)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P n (a α.2) (E α) := by
  classical
  have h_loc_10509 := uniformization_coord hE
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (joint_observable_of_uniformization hE) (x := fun α => sum_filtration_increments (w.sys P h7) n (a α.2) (E α))
    fun α => ⟨(com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).preserved_under_nonneg_shift _ (h_loc_10509 α),
      (com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) (ha α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)⟩
  simp only [FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
  rw [← Core.map_finset_sum_2]
  congr 1
  rw [AdditivePairingCone.sum_character_prod_type hK (w := fun α : NormalizedWeightCoordinates κ m => sum_filtration_increments (w.sys P h7) n (a α.2) (E α)) hmem]
  rfl

private theorem logarithmic_product_bound_1 {G e Λ T N : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (h_loc_17465 : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans hle_120
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have h_le_5366 : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := h_loc_17465.trans (hle_120.trans hGX)
  have lie_103 : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have h_loc_17227 : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have h_le_950 : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have h_le_7064 : 0 ≤ 2000 * N * S := by positivity
  have h_loc_19150 : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL h_le_7064
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX h_loc_17227 hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have size_le_theta_pow : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ lie_103 hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) size_le_theta_pow (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have h_ne_zero_861 : 0 ≤ 8 * S * N ^ 3 := by positivity
  have height_bound_prod : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left h_loc_19150 h_ne_zero_861).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have h_loc_4200 : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right height_bound_prod h_loc_4200.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) h_le_5366 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem exists_rational_sign_order_exponent : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : SignOrderData m) (J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (a α.2))
      (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q), siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : characteristic_locus → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        prime_power_residue_condition_1 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.map_105 P ((Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α).toEquivariantApproximation.toInv_100).Y B))
          ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
            optional_residue_weight (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g h_le_4956 Θ hΘ theta_pow_le_scale_1 κ m hm hκ Q _ a J B hB
  have ha : ∀ α : NormalizedWeightCoordinates κ m, nonnegative_function_family_bound sc.n (a α.2) := fun α => (J α).concatenate_intervals
  have h_loc_3686 : ∀ α : NormalizedWeightCoordinates κ m, siegel_uniformization_1 fun o => B o α := (joint_iff_marginals_and_independence.mp hB).1
  set x : NormalizedWeightCoordinates κ m → w.A.M.F := fun α => (J α).Y (fun o => B o α) with h_arg_1444
  set N : ℕ := Fintype.card (NormalizedWeightCoordinates κ m) + 1 with h_loc_22791
  have log_size_le : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [h_loc_22791]; push_cast; rw [hc]; nlinarith
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have h_le_3914 : sc.e ≤ (sc.T ^ 6)⁻¹ := h_le_4956.log_terms_le_fractional_powers.1.1
  have adj_101 : 0 < sc.T := by linarith
  have h_le_3998 : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_le_3914 (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h_le_7845 : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have h_loc_17465 : (N : ℝ) ≤ sc.T := log_size_le.trans (h_le_7845.trans theta_pow_le_scale_1)
  have hN1 : (1 : ℝ) ≤ N := by rw [h_loc_22791]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (NormalizedWeightCoordinates κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have h_le_4170 : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, h_loc_189⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α).mean _ (h_loc_3686 α)) (fun α _ => (J α).approx _ (h_loc_3686 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (logarithmic_product_bound_1 hT hle_120 hep he1 hN1 h_loc_17465 sc.bound_trans_eq)
  simp only [one_smul] at h_loc_189
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω (Finset.univ : Finset (NormalizedWeightCoordinates κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound fun o => B o α) →
      dist (w.A.map_105 P (x α)) (w.con_100 P sc.n (a α.2) E) ≤ sc.e)
    fun α _ => (J α).names _ (h_loc_3686 α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_loc_15201
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = N - 1 := by rw [h_loc_22791]; push_cast; ring
  have h_loc_13512 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_loc_17465 hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_15201 h_loc_189) h_loc_13512 ?_
  rintro P _ ⟨hn, hm'⟩ h7 Z int_109
  set E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n) := fun α o => Z o α.1 α.2 with h_loc_18443
  have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := uniformization_coord int_109.1
  have h_loc_11017 : (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        optional_residue_weight (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0)) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n a (fun o i => E (k, i) o) := by
    congr 1
    funext k
    simp only [optional_residue_weight, theta_signed_value, power_series_lift_zero_eq_self, h_loc_18443]
  rw [h_loc_11017, prime_power_uniformization_estimate w P h7 sc.n a ha E int_109.1]
  show dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α)) _ ≤ _
  have hsum : dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P sc.n (a α.2) (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (x α)) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (x α))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P sc.n (a α.2) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : NormalizedWeightCoordinates κ m, dist (w.A.map_105 P (x α)) (w.con_100 P sc.n (a α.2) (E α)) :=
          add_le_add hm' (dist_finset_sum_le_sum_dist_1 _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : NormalizedWeightCoordinates κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨h_loc_10509 α, int_109.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hfin : 21 * (N : ℝ) * sc.e ≤ sc.T * sc.e := by
    have h42 : 42 * Θ ^ 2 ≤ Θ ^ 6 := by
      have : (42 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
      nlinarith [sq_nonneg Θ]
    calc 21 * (N : ℝ) * sc.e ≤ 21 * (2 * Θ ^ 2) * sc.e := by gcongr
      _ = 42 * Θ ^ 2 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right h42 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right theta_pow_le_scale_1 hep.le
  refine hsum.trans (hfin.trans ?_)
  have h_loc_21124 : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ adj_101]
    nlinarith
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  refine h_loc_21124.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12

module
public import P.UniformScaleEstimate_M87392
public import P.FiniteWeightedFiberBound_M01786
public import P.UniformizationCoord_M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem prime_core_uniform_estimate (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : ℕ → ℝ → ℝ≥0) (ha : nonnegative_function_family_bound n a) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o α => E α o) (c : ℝ≥0) :
    (w.core P).exi_102 (c • prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o)) =
      c • prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P n a (E α) := by
  classical
  rw [Core.map_nnreal_smul]
  congr 1
  have h_loc_10509 := uniformization_coord hE
  obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar (joint_observable_of_uniformization hE) (x := fun α => sum_filtration_increments (w.sys P h7) n a (E α))
    fun α => ⟨(com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) ha).preserved_under_nonneg_shift _ (h_loc_10509 α), (com_125.Cone.equivariant_sum_filtration_increments (w.sys P h7) ha).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)⟩
  simp only [FlatUltrafilterModel.con_100, h7, ↓reduceDIte]
  rw [← Core.map_finset_sum_2]
  congr 1
  rw [AdditivePairingCone.sum_character_prod_type hK (w := fun α : NormalizedWeightCoordinates κ m => sum_filtration_increments (w.sys P h7) n a (E α)) hmem]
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

theorem exists_uniform_residue_exponent : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a)
      (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q), siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : NormalizedWeightCoordinates κ m → characteristic_locus → ZMod ((P : ℕ) ^ sc.n)),
        prime_power_residue_condition_1 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.map_105 P ((Inv_100.smul ((5 * m : ℕ) : ℝ≥0)
            (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100)).Y B))
          ((w.core P).exi_102 (((5 * m : ℕ) : ℝ≥0) • prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
            com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) sc.n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o))) ≤
          prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g h_le_4956 Θ hΘ theta_pow_le_scale_1 κ m hm hκ Q _ a J B hB
  have ha : nonnegative_function_family_bound sc.n a := (J 0).concatenate_intervals
  have h_loc_3686 : ∀ α : NormalizedWeightCoordinates κ m, siegel_uniformization_1 fun o => B o α := (joint_iff_marginals_and_independence.mp hB).1
  set x : NormalizedWeightCoordinates κ m → w.A.M.F := fun α => (J α.2).Y (fun o => B o α) with h_arg_1444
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
    (fun α _ => (J α.2).mean _ (h_loc_3686 α)) (fun α _ => (J α.2).approx _ (h_loc_3686 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (logarithmic_product_bound_1 hT hle_120 hep he1 hN1 h_loc_17465 sc.bound_trans_eq)
  simp only [one_smul] at h_loc_189
  have h_loc_15201 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω (Finset.univ : Finset (NormalizedWeightCoordinates κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound fun o => B o α) →
      dist (w.A.map_105 P (x α)) (w.con_100 P sc.n a E) ≤ sc.e)
    fun α _ => (J α.2).names _ (h_loc_3686 α)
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
  rintro P _ ⟨hn, hm'⟩ h7 E hE
  have h_loc_10509 : ∀ α, siegel_uniformization_1 (E α) := uniformization_coord hE.1
  rw [prime_core_uniform_estimate w P h7 sc.n a ha E hE.1]
  show dist (w.A.map_105 P (((5 * m : ℕ) : ℝ≥0) • prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α)) _ ≤ _
  rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
  have hsum : dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P sc.n a (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α)) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (x α)) +
          dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P (x α))
            (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P sc.n a (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : NormalizedWeightCoordinates κ m, dist (w.A.map_105 P (x α)) (w.con_100 P sc.n a (E α)) :=
          add_le_add hm' (dist_finset_sum_le_sum_dist_1 _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : NormalizedWeightCoordinates κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨h_loc_10509 α, hE.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hc : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have h_loc_3391 : 210 * Θ ^ 3 ≤ Θ ^ 6 := by
    have : (210 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 3]
    nlinarith [pow_pos (show (0:ℝ) < Θ by linarith) 3]
  have hfin : (((5 * m : ℕ) : ℝ≥0) : ℝ) * dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α : NormalizedWeightCoordinates κ m => w.con_100 P sc.n a (E α)) ≤ sc.T * sc.e := by
    calc _ ≤ (5 * Θ) * (21 * N * sc.e) := mul_le_mul hc hsum dist_nonneg (by linarith)
      _ ≤ (5 * Θ) * (21 * (2 * Θ ^ 2) * sc.e) := by gcongr
      _ = 210 * Θ ^ 3 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right h_loc_3391 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right theta_pow_le_scale_1 hep.le
  refine hfin.trans ?_
  have h_loc_21124 : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ adj_101]
    nlinarith
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  refine h_loc_21124.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration

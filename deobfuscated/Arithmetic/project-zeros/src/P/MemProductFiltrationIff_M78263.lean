module

public import P.ExistsUniquePowerSeriesLift_M14884
public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.PrimeIdealExtensionStep_M57646
public import P.ValuationBoundOfDerivationStability_M47497
public import P.SubspaceBoundOfTrivialKernel_M29584
public import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem bind_coordinates_inverse (c : ℤ) : (cast_int_matrix ℚ (gal_200 c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gal_200, cast_int_matrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem symmetric_power_shear (c : ℤ) (e : ℕ) : symmetric_power_matrix !![1, (c : ℚ); 0, 1] e = cast_int_matrix ℚ (exists_unique_power_series_lift c e) := by
  ext m n
  rw [IntegralMatrices.triangular_action_entry]
  simp [exists_unique_power_series_lift, cast_int_matrix]

theorem arithmetic_action_cast_le {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    arithmeticAction_1 W (cast_int_matrix ℚ (exists_unique_power_series_lift c N)) y (Fin.castLE hd m) =
      arithmeticAction_1 W (cast_int_matrix ℚ (exists_unique_power_series_lift c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [Ari_102.binary_map_apply_eq_sum, Ari_102.binary_map_apply_eq_sum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [exists_unique_power_series_lift, cast_int_matrix]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem shear_action_eq_zero_above_degree {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    arithmeticAction_1 W (cast_int_matrix ℚ (exists_unique_power_series_lift c N)) y m = 0 := by
  rw [Ari_102.binary_map_apply_eq_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [exists_unique_power_series_lift, cast_int_matrix, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem mem_product_filtration_iff (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.map_111 e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => arithmeticAction_1 A.M.W (cast_int_matrix ℚ (exists_unique_power_series_lift (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [IntegralMatrices.degree_filtration_eq_matrix_image, weighted_atlas_transform.PolynomialMatrixAction.mem_iinf_iff]
  refine forall_congr' fun v => ?_
  rw [IntegralMatrices.prime_ideal_extension_step, weighted_atlas_transform.PolynomialMatrix_10.map_symmetric_power_eq_inverse_image (E.det v), int_102.Sub.mem_matrix_preimage_iff, IntegralMatrices.exists_nonzero_coeff_expansion,
    weighted_atlas_transform.mem_coordinate_product_iff, hR v, E.cast v, hg v, bind_coordinates_inverse, symmetric_power_shear]

theorem mem_degree_filtration_iff_truncate (E : IntegralUnimodularTuple A k) (node : Fin k → ℤ) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = gal_200 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.map_111 N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.map_111 (d + 1)).1 := by
  rw [mem_product_filtration_iff E node hg hR, mem_product_filtration_iff E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [arithmetic_action_cast_le _ hd y hy] at hm
  · by_cases h_le_3771 : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← arithmetic_action_cast_le _ hd y hy] at hm
      exact hm
    · rw [shear_action_eq_zero_above_degree _ y hy m (by omega)]
      exact zero_mem _


end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialMatrix_5

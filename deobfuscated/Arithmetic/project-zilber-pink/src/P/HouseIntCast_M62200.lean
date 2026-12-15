module
public import P.GaloisScaleData_M64671
public import P.OnePointFactorNeZero_M98421

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisInvariance
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def integral_galois_matrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem integral_galois_matrix_to_field : (toF (integral_galois_matrix (L := L)) : Matrix (Fin 2) (Fin 2) L) = weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, integral_galois_matrix, weighted_atlas_transform.projective_point_matrix]

private theorem exists_integral_galois_entry (i l : Fin 2) : ∃ x : ℤ, integral_galois_matrix (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [integral_galois_matrix], by omega⟩
  · exact ⟨1, by simp [integral_galois_matrix], by omega⟩
  · exact ⟨-1, by simp [integral_galois_matrix], by omega⟩
  · exact ⟨0, by simp [integral_galois_matrix], by omega⟩

private theorem exists_incidence_integer (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, weighted_incidence_operator ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨-c, by simp [weighted_incidence_operator], by simp⟩
  · exact ⟨0, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩

private theorem house_int_cast_2 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def weighted_data_of_integral_filtration (w : FlatUltrafilterModel L) {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : is_bounded_integral_filtration y R₁) :
    weighted_atlas_transform.Data_1 w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (integral_galois_matrix (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [integral_galois_matrix_to_field, weighted_atlas_transform.projective_point_matrix, Matrix.det_fin_two]
    · simpa using D.det v
  exists_uniform_weight_relation := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, integral_galois_matrix_to_field, weighted_atlas_transform.projective_point_matrix, weighted_incidence_operator]
    · simp [hg, integral_galois_matrix_to_field, weighted_atlas_transform.projective_point_matrix, weighted_incidence_operator]
    · simpa using D.exists_uniform_weight_relation (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def galois_weighted_transform (w : FlatUltrafilterModel L) {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.type_a_weight_parity_condition y) {R₁ : ℕ} (hyI : is_bounded_integral_filtration y R₁) : w.IntegralUnimodularLifts (k + 1) where
  toData_1 := weighted_data_of_integral_filtration w cN D hg y hyI
  exists_factorial_unit_threshold_of_std := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)) integral_galois_matrix
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [weighted_data_of_integral_filtration]
    · simp [weighted_data_of_integral_filtration, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [integral_galois_matrix, Matrix.det_fin_two]
    · simp [weighted_incidence_operator, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [weighted_data_of_integral_filtration] using hyf
    · simpa [weighted_data_of_integral_filtration] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have hle_101 : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := exists_integral_galois_entry (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, house_int_cast_2]
      exact_mod_cast hx1.trans hle_101
    · obtain ⟨x, hx, hxc⟩ := exists_incidence_integer (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, house_int_cast_2]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem flat_model_height_sum_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {m : ℕ} (E : w.IntegralUnimodularLifts m) {T X : ℝ} (hT : 100 ≤ T)
    (h_le_957 : 500 ≤ X) (h_le_169 : T ≤ X) (h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ X) (h_loc_22387 : ∑ v, w.height_1 (E.z v) ≤ X)
    (h_le_6254 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (extension_size_le : w.extension_set_of_finset ≤ T) (h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ ≤ 1 / 4 := by
  have h_loc_21076 : (0 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := Nat.cast_nonneg _
  have hle_101 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_loc_173 : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) := by
    rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by
        have : 0 < E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hle_101])
  have h_loc_21703 : Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hle_101])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, h_le_6254, h_loc_4634, h_le_957]
  have h_loc_24386 : 0 ≤ X := by linarith only [h_le_957]
  have h_ne_zero_861 : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) := by positivity
  have hA : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_loc_21703 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_loc_21076 h_loc_4634 2) (by positivity))
  have h_loc_24499 : w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right extension_size_le h_ne_zero_861
    have h2 := mul_le_mul h_le_169 (show (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) h_ne_zero_861 h_loc_24386
    linarith only [h1, h2]
  have hI : ∑ v, w.height_1 (E.z v) + w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [h_loc_24499, h_loc_22387]
  have hE : unimodular_tuple_degree w E = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v, w.height_1 (E.z v) +
      w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ))) := rfl
  have hB1 : unimodular_tuple_degree w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 2 * X by linarith only [h_loc_4634])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have h_loc_5487 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have submodule_independence : (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 h_loc_5487).trans
      (mul_le_mul_of_nonneg_right (h_ne_zero_817.trans h_le_169) (by positivity))
  have h_le_1033 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_loc_3245 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_loc_3245, h_le_957]
  have h_le_4963 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
  rw [div_le_iff₀ ω.lambda_pos]
  linarith only [submodule_independence, h_le_1033, h_le_4963, hΛ]

theorem flat_model_parameter_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.height_1 (D.z v) ≤ B) (exh_100 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (extension_size_le : w.extension_set_of_finset ≤ T)
    (h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.type_a_weight_parity_condition y) {R₁ : ℕ} (hyI : is_bounded_integral_filtration y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.height_1 y ≤ R) :
    ∃ E : w.IntegralUnimodularLifts (k + 1), (∀ v : Fin k, E.exists_factorial_unit_threshold_of_std v.castSucc = weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)) ∧
      E.exists_factorial_unit_threshold_of_std (Fin.last k) = integral_galois_matrix ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ ≤ 1 / 4 := by
  set E := galois_weighted_transform w cN D hg hfin (by omega) y hyf hyI with h_loc_18443
  refine ⟨E, fun v => by simp [h_loc_18443, galois_weighted_transform], by simp [h_loc_18443, galois_weighted_transform],
    fun v => by simp [h_loc_18443, galois_weighted_transform, weighted_data_of_integral_filtration], fun v => by simp [h_loc_18443, galois_weighted_transform, weighted_data_of_integral_filtration],
    by simp [h_loc_18443, galois_weighted_transform, weighted_data_of_integral_filtration], by simp [h_loc_18443, galois_weighted_transform, weighted_data_of_integral_filtration], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_le_957 : 500 ≤ X := by rw [hX]; nlinarith only [matrix_comparison_of_local_data, hS]
  have h_loc_866 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have h_le_169 : T ≤ X := by
    have := h_loc_866 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, matrix_comparison_of_local_data, hT]
  have h_loc_312 : (k : ℝ) ≤ X := by
    have := h_loc_866 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_loc_19715 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h_loc_18443, galois_weighted_transform, weighted_data_of_integral_filtration, Fin.sum_univ_castSucc]
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_loc_866 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [h_loc_19715]
    linarith only [h1, h2, hR₁]
  have h_loc_18808 : ∑ v, w.height_1 (E.z v) = ∑ v, w.height_1 (D.z v) + w.height_1 y := by
    simp [h_loc_18443, galois_weighted_transform, weighted_data_of_integral_filtration, Fin.sum_univ_castSucc]
  have h_loc_22387 : ∑ v, w.height_1 (E.z v) ≤ X := by
    have h1 : ∑ v, w.height_1 (D.z v) ≤ k * B := by
      calc ∑ v, w.height_1 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_loc_866 (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [h_loc_18808]
    nlinarith only [h1, h2, hyh, matrix_comparison_of_local_data, hB0, hR1]
  have h_le_121 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (exh_100 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have hle_101 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_le_6254 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [hle_101]) h_le_121
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_169 2
    linarith only [h1, h2, h3, h_loc_312]
  exact flat_model_height_sum_estimate w E hT h_le_957 h_le_169 h_loc_4634 h_loc_22387 h_le_6254 extension_size_le h_ne_zero_817 hΛ

end com_125.Field.Quantitative_1.GaloisInvariance

module
public import P.GaloisScaleData_M64671
public import P.OnePointFactorNeZero_M98421

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisOrbits_6

private theorem incidence_integer_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, weighted_incidence_operator ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨-c, by simp [weighted_incidence_operator], by simp⟩
  · exact ⟨0, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩

private theorem house_int_cast (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem house_incidence_le (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((weighted_incidence_operator a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [weighted_incidence_operator, h1, hz, hneg] <;> linarith

private theorem house_sum_bound {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (h_loc_10277 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (exh_100 v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 h_loc_10277
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem extension_size_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {m : ℕ} (E : w.IntegralUnimodularLifts m) {X : ℝ} (h_le_957 : 500 ≤ X)
    (h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ X) (h_loc_22387 : ∑ v, w.height_1 (E.z v) ≤ X) (extension_size_le : w.extension_set_of_finset ≤ X)
    (h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ X) (h_le_6254 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ ≤ 1 / 4 := by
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
  have h_ne_zero_861 : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) := mul_nonneg (by positivity) h_loc_173
  have hA : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_loc_21703 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_loc_21076 h_loc_4634 2) (by positivity))
  have h_loc_24499 : w.extension_set_of_finset * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul extension_size_le (by nlinarith only [hA]) h_ne_zero_861 h_loc_24386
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
    (mul_le_mul_of_nonneg_left hB1 h_loc_5487).trans (mul_le_mul_of_nonneg_right h_ne_zero_817 (by positivity))
  have h_le_1033 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_loc_3245 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_loc_3245, h_le_957]
  rw [div_le_iff₀ ω.lambda_pos]
  linarith only [submodule_independence, h_le_1033, hΛ]

end GaloisOrbits_6

open GaloisOrbits_6 in
theorem parity_weight_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.height_1 (D.z v) ≤ B) (exh_100 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (extension_size_le : w.extension_set_of_finset ≤ T)
    (h_ne_zero_817 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (h_loc_10277 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.type_a_weight_parity_condition y) {R₁ : ℕ} (hyI : is_bounded_integral_filtration y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.height_1 y ≤ R) :
    ∃ E : w.IntegralUnimodularLifts (k + 1), (∀ v : Fin k, E.exists_factorial_unit_threshold_of_std v.castSucc = weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)) ∧
      E.exists_factorial_unit_threshold_of_std (Fin.last k) = weighted_incidence_operator a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * unimodular_tuple_degree w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, abv_100, hH⟩ : ∃ E : w.IntegralUnimodularLifts (k + 1),
      (∀ v : Fin k, E.exists_factorial_unit_threshold_of_std v.castSucc = weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)) ∧
      E.exists_factorial_unit_threshold_of_std (Fin.last k) = weighted_incidence_operator a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      toData_1 :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (weighted_incidence_operator a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, weighted_incidence_operator, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          exists_uniform_weight_relation := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, weighted_incidence_operator]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, weighted_incidence_operator]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.exists_uniform_weight_relation (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      exists_factorial_unit_threshold_of_std := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))
        (weighted_incidence_operator a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [weighted_incidence_operator, Matrix.det_fin_two]
        | cast v => simp [weighted_incidence_operator, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := house_incidence_le a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := incidence_integer_bound (L := L) (cN v) i l
          rw [hx, house_int_cast]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, abv_100, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_le_957 : 500 ≤ X := by rw [hX]; nlinarith only [matrix_comparison_of_local_data, hS]
  have h_loc_866 : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z h_loc_8439 hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz h_loc_8439 (by linarith only [hS])
  have h_le_3251 : R ≤ X := by
    have := h_loc_866 R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, matrix_comparison_of_local_data, hR1]
  have h_le_169 : T ≤ X := by
    have := h_loc_866 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, matrix_comparison_of_local_data, hT]
  have h_loc_312 : (k : ℝ) + 1 ≤ X := by
    have := h_loc_866 2 (by norm_num) (by linarith only [hS]); linarith only [this, matrix_comparison_of_local_data]
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 2 * X := by
    unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, abv_100]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_loc_866 R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, h_le_3251]
  have h_loc_22387 : ∑ v, w.height_1 (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.height_1 (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.height_1 (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_loc_866 B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, h_le_3251]
  have h_le_6254 : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have h_le_121 := house_sum_bound (L := L) cN a exh_100 h_loc_10277
    have hle_101 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at h_le_121
    have h1 := Real.log_le_log (by linarith only [hle_101]) h_le_121
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_169 2
    nlinarith only [h1, h2, h3, h_loc_312, h_le_957]
  have h_le_8634 : (2 * X) ^ 8 ≤ ω.Λ := by
    have h_loc_9582 : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have h_loc_102 : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_le_957]) (by norm_num)
    have field_condition_of_matrix_valuation : X ^ 9 = X * X ^ 8 := by ring
    rw [h_loc_9582]
    nlinarith only [hp, h_loc_102, field_condition_of_matrix_valuation, h_le_957, hΛ]
  exact extension_size_estimate w E (by linarith only [h_le_957]) h_loc_4634 h_loc_22387 (by linarith only [extension_size_le, h_le_169, h_le_957])
    (by linarith only [h_ne_zero_817, h_le_169, h_le_957]) h_le_6254 h_le_8634

end com_125.Field.Quantitative_1.GaloisDistributions

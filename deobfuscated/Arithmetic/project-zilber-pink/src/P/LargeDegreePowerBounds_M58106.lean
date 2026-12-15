module
public import P.PeriodUniformization_M74610
public import P.ExistsWeightApproximation_M98102
import P.PrimePowerSumEqSumComponents_M87564

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticCharacteristicLocus

theorem subgradient_estimate_of_antitone {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_loc_24386 : 0 < X := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have spe_100 : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have abv_100 : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem cast_zmod_prime_pow_val {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem exists_incidence_integer (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, weighted_incidence_operator ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨-c, by simp [weighted_incidence_operator], by simp⟩
  · exact ⟨0, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩

theorem house_int_cast_2 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem matrix_one_diag (c : ℤ) : weighted_incidence_operator ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ weighted_incidence_operator ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    weighted_incidence_operator ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ weighted_incidence_operator ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [weighted_incidence_operator]

theorem le_one_of_sq_le_half {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem incidence_at_point_eq_zero {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    matrix_pair_value f (weighted_incidence_operator ((c : ℤ) : 𝓞 L)) (weighted_atlas_transform.field_range_le_of_ratios_generate (((c : K)) : OnePoint K)) = 0 := by
  simp [matrix_pair_value, weighted_incidence_operator, weighted_atlas_transform.field_range_le_of_ratios_generate]


theorem large_degree_power_bounds {k GradedDomain R B T extension_set_of_finset continuous_dbar_norm_sq_sum h_mem_1919 Hn hu Adj_101 : ℝ} (hk : 3 ≤ k) (h_loc_5131 : GradedDomain = 0 ∨ 1 ≤ GradedDomain) (h_loc_5714 : GradedDomain ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (extension_size_le : extension_set_of_finset ≤ T) (h_loc_5487 : 0 ≤ continuous_dbar_norm_sq_sum) (h_mem_1318 : 1 ≤ h_mem_1919) (hcard : continuous_dbar_norm_sq_sum * h_mem_1919 ≤ T)
    (h_loc_5617 : 1 ≤ Hn) (h_le_7429 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (h_mem_2392 : Adj_101 = (k + 2) * (R + B + T + 100)) :
    300 ≤ Adj_101 ∧ k * GradedDomain ≤ Adj_101 ∧ k * B ≤ Adj_101 ∧ B ≤ Adj_101 ∧ extension_set_of_finset ≤ Adj_101 ∧ 2 * R + 1 ≤ Adj_101 ∧ continuous_dbar_norm_sq_sum ≤ Adj_101 ∧
      Real.log (2 * Hn * k * GradedDomain) ≤ Adj_101 ∧ 0 ≤ Real.log (2 * Hn * k * GradedDomain) ∧
      Real.log (2 * (Hn + hu) * (k * GradedDomain + 1)) ≤ Adj_101 ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * GradedDomain + 1)) := by
  have h_loc_9034 : 0 ≤ GradedDomain := by rcases h_loc_5131 with h | h <;> linarith
  have hlo_118 : 0 ≤ R := h_loc_9034.trans h_loc_5714
  have adj_101 : 0 ≤ T := by linarith
  have h_loc_23798 : 0 < k := by linarith
  have val_151 : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have h_loc_23965 : Adj_101 = k * A + 2 * A := by rw [h_mem_2392, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have h_loc_24641 : k ≤ k * A := le_mul_of_one_le_right h_loc_23798.le (by linarith)
  have h_le_203 : A ≤ k * A := le_mul_of_one_le_left (by linarith) val_151
  have h_le_706 : k * GradedDomain ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_loc_23798.le
  have h_loc_22556 : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_loc_23798.le
  have hTS : T ≤ Adj_101 := by linarith
  have h_le_5569 : continuous_dbar_norm_sq_sum ≤ T := by
    have := le_mul_of_one_le_right h_loc_5487 h_mem_1318
    linarith
  have h_lt_1015 : 0 < Hn := by linarith
  have h_loc_7656 : 0 ≤ k * GradedDomain := mul_nonneg h_loc_23798.le h_loc_9034
  have hX1 : 0 < k * GradedDomain + 1 := by linarith
  have h_le_5420 : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases h_loc_5131 with h0 | h_loc_15998
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos h_lt_1015) h_loc_23798).ne' (by linarith : (0 : ℝ) < GradedDomain).ne',
        Real.log_mul (mul_pos two_pos h_lt_1015).ne' h_loc_23798.ne', Real.log_mul two_ne_zero h_lt_1015.ne']
      have transcendence_basis_specialization_step := Real.log_le_sub_one_of_pos h_loc_23798
      have mul_mem_both := Real.log_le_sub_one_of_pos (show (0 : ℝ) < GradedDomain by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases h_loc_5131 with h0 | h_loc_15998
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 val_151) h_loc_15998)
  · have hpos : 0 < 2 * (Hn + hu) * (k * GradedDomain + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * GradedDomain + 1) ≤ 4 * Hn * (k * GradedDomain + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) h_lt_1015).ne' hX1.ne', Real.log_mul (by norm_num) h_lt_1015.ne']
    have exists_affine_fourth_power_repr : Real.log 4 ≤ 2 := by
      have finite_prime_condition_of_max_valuation_diff : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have mul_mem_both := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem exists_bounded_integer_lift (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.pow_100 P n a ∧ ((s : ℤ) : prime_field_alg_closure P) = w.ι P hP a := by
  refine ⟨(((w.prime_power_reduction P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.prime_power_residue_data P hP n a, w.prime_power_sum_eq_sum_components hP]
  · rw [w.residue_embedding_eq_cast_1 P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.prime_power_reduction P hP (m + 1) a).val : ℕ) : prime_field_alg_closure P) =
        (((w.prime_power_reduction P hP 1 a).val : ℕ) : prime_field_alg_closure P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.prime_power_residue_data P hP (m + 1) a]
        exact (cast_zmod_prime_pow_val (P : ℕ) (by omega) _).symm
    exact key n

theorem log_ceil_pow_le {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem log_sup_nat_abs_le {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [wed_100]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact exh_100 v

theorem mul_sq_mul_le_fourth_pow {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (h_loc_24386 : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX h_loc_24386 (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) h_loc_24386)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end ArithmeticCharacteristicLocus

end com_125.Field.Quantitative_1

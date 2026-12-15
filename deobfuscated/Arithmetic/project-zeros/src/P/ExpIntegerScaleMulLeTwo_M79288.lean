module

public import P.UltrascaleParameterBounds_M71440
public import P.NumberFieldApproximationData_M04769
public import P.LogarithmicScaleBounds_M35918
public import P.WtNonneg_M99748

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.PrimeWeightCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open Classical

theorem ultrascale_bounds_mono {c c' : ℕ} {Θ h η : ℝ} {sc : RationalUltrascale} {n M M' : ℕ} (hs : LogarithmicScaleBounds_1 c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : UltrascaleParameterBounds c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  log_growth_bound_1 := by rw [hn]; exact hs.log_growth_bound_1
  hT := hs.hT
  coeff_gap_sub_one := hs.coeff_gap_sub_one
  error_le_inv_two_pow := hs.error_le_inv_two_pow
  measure_eq_of_bound := by rw [hn]; exact hs.measure_eq_of_bound

theorem exp_integer_scale_mul_le_two_1 {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 10000) : Real.exp (integer_scale η * η) ≤ 2 := by
  have h1 : (integer_scale η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold integer_scale; exact (Int.ceil_lt_add_one _).le
  have h2 : (integer_scale η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (integer_scale η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem integer_scale_nonneg_1 {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ integer_scale η := by
  unfold integer_scale
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem weight_at_integer_scale_le (a : RootEnumerationCertificate) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 10000) (m : ℕ) :
    RootEnumerationCertificate.wt a η m 0 (integer_scale η) ≤ m := by
  calc RootEnumerationCertificate.wt a η m 0 (integer_scale η) ≤ m * (Real.exp (integer_scale η * η) - 1) :=
        root_weight_le_exp_sub_one a ha hη.le m (integer_scale_nonneg_1 hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [exp_integer_scale_mul_le_two_1 hη h_le_3447]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem refined_approximation_le_one (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : RootEnumerationCertificate.exists_refined_invariant_approximation f j k ≤ 1 := by
  unfold RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem weighted_count_estimate_le {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (h_le_3447 : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold weighted_count_estimate
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_5629 : ∀ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := weight_at_integer_scale_le (indexed_root_certificate m f α) (fun j k => refined_approximation_le_one _ j k) hη h_le_3447 m
    have hw0 := wt_nonneg (indexed_root_certificate m f α) hη.le m 0 (integer_scale η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) exh_100
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_loc_5629 α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

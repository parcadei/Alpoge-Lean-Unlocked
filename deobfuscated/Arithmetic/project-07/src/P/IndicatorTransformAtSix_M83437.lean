module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace PolynomialCoefficients_14

theorem exponent_eq_of_weight_and_coordinate {lam : ℚ} {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m') (h0 : m 0 = m' 0) :
    m = m' := by
  have h1 : (m 1 : ℚ) = m' 1 := by
    simp only [wt, h0] at h
    linarith
  have h_loc_21736 : m 1 = m' 1 := by exact_mod_cast h1
  ext i
  fin_cases i
  · exact h0
  · exact h_loc_21736

theorem coeff_weighted_part {f : BinaryPolynomial_1} {lam μ : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hw : wt lam m = μ) : (divided_difference_bound f lam μ).coeff (m 0) = f.coeff m := by
  rw [divided_difference_bound, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro b hb dedekind_bound_of_eliminant
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    rw [Finset.mem_filter] at hb
    exfalso
    exact dedekind_bound_of_eliminant (exponent_eq_of_weight_and_coordinate (hb.2.trans hw.symm) h)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) h

theorem exists_support_weight_of_coeff_ne_zero {f : BinaryPolynomial_1} {lam μ : ℚ} {n : ℕ}
    (h : (divided_difference_bound f lam μ).coeff n ≠ 0) : ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = n := by
  rw [divided_difference_bound, Polynomial.finsetSum_coeff] at h
  obtain ⟨m, hm, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hn
  rw [Polynomial.coeff_monomial] at eva_108
  exact eva_108 (by simp [hn])

theorem exists_minimal_weight_exponent {f : BinaryPolynomial_1} {lam μ : ℚ} (h : NonvanishingThetaIndex f lam μ) :
    ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = (divided_difference_bound f lam μ).natTrailingDegree ∧
      ∀ m' ∈ f.support, wt lam m' = μ → m 0 ≤ m' 0 := by
  obtain ⟨m₀, hm₀, hw₀⟩ := h.2
  have hE : divided_difference_bound f lam μ ≠ 0 := by
    intro hE
    have h0 := coeff_weighted_part hm₀ hw₀
    rw [hE, Polynomial.coeff_zero] at h0
    exact (mem_support_iff.1 hm₀) h0.symm
  have hc : (divided_difference_bound f lam μ).coeff (divided_difference_bound f lam μ).natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hE
  obtain ⟨m, hm, hw, ht⟩ := exists_support_weight_of_coeff_ne_zero hc
  refine ⟨m, hm, hw, ht, fun m' hm' hw' => ?_⟩
  rw [ht]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [coeff_weighted_part hm' hw']
  exact mem_support_iff.1 hm'

theorem binary_eval_support_sum (f : BinaryPolynomial_1) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) =
      ∑ m ∈ f.support, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := by
  rw [ev, eval_eq']
  push_cast
  simp [Fin.prod_univ_two]

theorem weighted_monomial_bound {u v κ : ℝ} {lam : ℚ} {i j t s : ℕ} (hu : 0 < u) (wed_100 : 1 ≤ v) (h_loc_8506 : 0 ≤ κ)
    (h_le_1469 : κ ≤ 1) (h_loc_19037 : u ≤ κ * v ^ (lam : ℝ)) (exists_strip_exp_power : t < i)
    (hw : (i : ℚ) * lam + j ≤ t * lam + s) : u ^ i * v ^ j ≤ κ * (u ^ t * v ^ s) := by
  have height_cons_one_le_sum : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = t + (n + 1) := ⟨i - t - 1, by omega⟩
  have h1 : u ^ (n + 1) ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le h_loc_19037 _
  have h2 : κ ^ (n + 1) ≤ κ := pow_le_of_le_one h_loc_8506 h_le_1469 (by omega)
  have h3 : (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j ≤ v ^ s := by
    rw [← Real.rpow_mul_natCast height_cons_one_le_sum.le, ← Real.rpow_natCast v j, ← Real.rpow_add height_cons_one_le_sum,
      ← Real.rpow_natCast v s]
    apply Real.rpow_le_rpow_of_exponent_le wed_100
    have h4 : lam * ((n + 1 : ℕ) : ℚ) + j ≤ s := by
      push_cast at hw ⊢
      linarith
    exact_mod_cast h4
  have h_loc_9170 : 0 ≤ v ^ j := pow_nonneg height_cons_one_le_sum.le _
  have h_ne_zero_17 : 0 ≤ (v ^ (lam : ℝ)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg height_cons_one_le_sum.le _) _
  have h5 : u ^ (n + 1) * v ^ j ≤ κ * v ^ s :=
    calc u ^ (n + 1) * v ^ j ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j :=
          mul_le_mul_of_nonneg_right h1 h_loc_9170
      _ = κ ^ (n + 1) * ((v ^ (lam : ℝ)) ^ (n + 1) * v ^ j) := by ring
      _ ≤ κ ^ (n + 1) * v ^ s := mul_le_mul_of_nonneg_left h3 (pow_nonneg h_loc_8506 _)
      _ ≤ κ * v ^ s := mul_le_mul_of_nonneg_right h2 (pow_nonneg height_cons_one_le_sum.le _)
  calc u ^ (t + (n + 1)) * v ^ j = u ^ t * (u ^ (n + 1) * v ^ j) := by ring
    _ ≤ u ^ t * (κ * v ^ s) := mul_le_mul_of_nonneg_left h5 (pow_nonneg hu.le _)
    _ = κ * (u ^ t * v ^ s) := by ring

theorem monomial_le_delta_mul {u v δ : ℝ} {t j s : ℕ} (hu : 0 ≤ u) (wed_100 : 1 ≤ v) (hδ : 0 ≤ δ)
    (h_le_4695 : 1 ≤ δ * v) (hjs : j < s) : u ^ t * v ^ j ≤ δ * (u ^ t * v ^ s) := by
  have h_loc_9170 : 0 ≤ v ^ j := pow_nonneg (by linarith) _
  have h1 : v ^ j ≤ δ * v ^ s :=
    calc v ^ j ≤ (δ * v) * v ^ j := le_mul_of_one_le_left h_loc_9170 h_le_4695
      _ = δ * v ^ (j + 1) := by ring
      _ ≤ δ * v ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ wed_100 hjs) hδ
  calc u ^ t * v ^ j ≤ u ^ t * (δ * v ^ s) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
    _ = δ * (u ^ t * v ^ s) := by ring

theorem mul_pow_pow_le_of_slope {u v A : ℝ} {h_loc_24045 : ℚ} {i j t s : ℕ} (hu : 0 < u) (wed_100 : 1 ≤ v) (hA : 1 ≤ A)
    (h_le_5357 : A * v ^ (h_loc_24045 : ℝ) ≤ u) (exists_strip_exp_power : i < t) (hj : (j : ℚ) ≤ s + h_loc_24045 * (t - i)) :
    A * (u ^ i * v ^ j) ≤ u ^ t * v ^ s := by
  have height_cons_one_le_sum : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = i + (n + 1) := ⟨t - i - 1, by omega⟩
  have hw : 0 ≤ v ^ (h_loc_24045 : ℝ) := Real.rpow_nonneg height_cons_one_le_sum.le _
  have h1 : A * (v ^ (h_loc_24045 : ℝ)) ^ (n + 1) ≤ u ^ (n + 1) :=
    calc A * (v ^ (h_loc_24045 : ℝ)) ^ (n + 1) ≤ A ^ (n + 1) * (v ^ (h_loc_24045 : ℝ)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (pow_nonneg hw _)
      _ = (A * v ^ (h_loc_24045 : ℝ)) ^ (n + 1) := by ring
      _ ≤ u ^ (n + 1) := pow_le_pow_left₀ (mul_nonneg (by linarith) hw) h_le_5357 _
  have h2 : v ^ j ≤ v ^ s * (v ^ (h_loc_24045 : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast height_cons_one_le_sum.le, ← Real.rpow_natCast v j, ← Real.rpow_natCast v s,
      ← Real.rpow_add height_cons_one_le_sum]
    apply Real.rpow_le_rpow_of_exponent_le wed_100
    have h3 : (j : ℚ) ≤ s + h_loc_24045 * ((n + 1 : ℕ) : ℚ) := by
      push_cast at hj ⊢
      linarith
    exact_mod_cast h3
  have hui : 0 ≤ u ^ i := pow_nonneg hu.le _
  have hvs : 0 ≤ v ^ s := pow_nonneg height_cons_one_le_sum.le _
  calc A * (u ^ i * v ^ j) ≤ A * (u ^ i * (v ^ s * (v ^ (h_loc_24045 : ℝ)) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hui) (by linarith)
    _ = u ^ i * v ^ s * (A * (v ^ (h_loc_24045 : ℝ)) ^ (n + 1)) := by ring
    _ ≤ u ^ i * v ^ s * u ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hui hvs)
    _ = u ^ (i + (n + 1)) * v ^ s := by ring

def indicator_transform_at_six (lam h_loc_24045 : ℚ) (κ A c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ) ∧
    A * (z.2 : ℝ) ^ (h_loc_24045 : ℝ) ≤ z.1}

theorem exists_positive_dominance_constants {f : BinaryPolynomial_1} {lam h_loc_24045 : ℚ} {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (htop : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀)
    (hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_loc_24045 * (m₀ 0 - m 0)) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∀ A c : ℝ, C ≤ A → C ≤ c → binary_polynomial_value_condition_1 f (indicator_transform_at_six lam h_loc_24045 κ A c) := by
  have hc₀ : f.coeff m₀ ≠ 0 := mem_support_iff.1 hm₀
  set a : ℝ := |(f.coeff m₀ : ℝ)| with h_arg_1638
  have ha : 0 < a := abs_pos.2 (by exact_mod_cast hc₀)
  set M : ℝ := ∑ m ∈ f.support, |(f.coeff m : ℝ)| with h_arg_10869
  have haM : a ≤ M :=
    Finset.single_le_sum (f := fun m => |(f.coeff m : ℝ)|) (fun m _ => abs_nonneg _) hm₀
  have hM : 0 < M := ha.trans_le haM
  set δ : ℝ := a / (2 * M) with h_arg_4088
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_arg_4088, div_le_one (by positivity)]
    linarith
  have h_le_5094 : δ * M = a / 2 := by
    rw [h_arg_4088]
    field_simp
  refine ⟨δ, δ⁻¹, hδ, (one_le_inv₀ hδ).2 hδ1, fun A c hA hc => ?_⟩
  refine ⟨|f.coeff m₀| / 2, by positivity, fun z hz m hm => ?_⟩
  obtain ⟨coordinate_height_bound_one, h_arg_14344, bounded_integral_weighted_coeff, h_analytic_18⟩ := hz
  have integral_finset : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hv1 : 1 ≤ (z.2 : ℝ) := by linarith
  have height_cons_one_le_sum : 0 < (z.2 : ℝ) := by linarith
  have hu : 0 < (z.1 : ℝ) := by exact_mod_cast coordinate_height_bound_one
  have h_le_4695 : 1 ≤ δ * (z.2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans bounded_integral_weighted_coeff.le) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have h_ne_zero_893 : 1 ≤ δ * A := by
    have h := mul_le_mul_of_nonneg_left hA hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hA1 : 1 ≤ A := integral_finset.trans hA
  set P : ℝ := (z.1 : ℝ) ^ m₀ 0 * (z.2 : ℝ) ^ m₀ 1 with h_arg_7160
  have h_loc_11765 : ∀ m : Fin 2 →₀ ℕ, 0 ≤ (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 :=
    fun m => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg height_cons_one_le_sum.le _)
  have hP : 0 ≤ P := h_loc_11765 m₀
  have h_loc_18716 : ∀ m ∈ f.support, m ≠ m₀ → (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ δ * P := by
    intro m hm eva_108
    have hw := htop m hm
    simp only [wt] at hw
    have hmono := h_loc_11765 m
    rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
    · have h1 := mul_pow_pow_le_of_slope hu hv1 hA1 h_analytic_18 h (hleft m hm h)
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1
          ≤ (δ * A) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := le_mul_of_one_le_left hmono h_ne_zero_893
        _ = δ * (A * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)) := by ring
        _ ≤ δ * P := mul_le_mul_of_nonneg_left h1 hδ.le
    · have h1 : (m 1 : ℚ) ≤ m₀ 1 := by
        rw [h] at hw
        linarith
      have h_loc_21736 : m 1 ≤ m₀ 1 := by exact_mod_cast h1
      have h2 : m 1 < m₀ 1 := by
        refine lt_of_le_of_ne h_loc_21736 fun h3 => eva_108 ?_
        ext i
        fin_cases i
        · exact h
        · exact h3
      rw [h]
      exact monomial_le_delta_mul hu.le hv1 hδ.le h_le_4695 h2
    · exact weighted_monomial_bound hu hv1 hδ.le hδ1 h_arg_14344 h hw
  have szp_100 : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ P := by
    intro m hm
    by_cases eva_108 : m = m₀
    · rw [eva_108]
    · exact (h_loc_18716 m hm eva_108).trans (mul_le_of_le_one_left hP hδ1)
  set R : ℝ := ∑ m ∈ f.support.erase m₀, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)
    with h_arg_11316
  have hR : |R| ≤ δ * M * P := by
    calc |R| ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)| * (δ * P) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨eva_108, hm'⟩ := Finset.mem_erase.1 hm
          rw [abs_mul, abs_of_nonneg (h_loc_11765 m)]
          exact mul_le_mul_of_nonneg_left (h_loc_18716 m hm' eva_108) (abs_nonneg _)
      _ = (∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)|) * (δ * P) := by rw [Finset.sum_mul]
      _ ≤ M * (δ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ = δ * M * P := by ring
  have hF : ((ev f z : ℚ) : ℝ) = (f.coeff m₀ : ℝ) * P + R := by
    rw [binary_eval_support_sum, ← Finset.add_sum_erase _ _ hm₀]
  have hei_109 : a / 2 * P ≤ |((ev f z : ℚ) : ℝ)| := by
    have h1 := abs_add_le ((f.coeff m₀ : ℝ) * P + R) (-R)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hP] at h1
    rw [hF]
    have h2 : a * P - δ * M * P = a / 2 * P := by rw [h_le_5094]; ring
    linarith
  have key :
      |(f.coeff m₀ : ℝ)| / 2 * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| := by
    rw [abs_of_pos hu, abs_of_pos height_cons_one_le_sum]
    calc |(f.coeff m₀ : ℝ)| / 2 * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) ≤ a / 2 * P :=
          mul_le_mul_of_nonneg_left (szp_100 m hm) (by positivity)
      _ ≤ |((ev f z : ℚ) : ℝ)| := hei_109
  exact_mod_cast key

end PolynomialCoefficients_14

end w_arith.Deduction_1.BinaryValues_1

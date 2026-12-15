module
public import P.DegreeMajorant_M53100

public section

namespace Corollaries_1

open AbcStatement_1 NumberField IsDedekindDomain Module Height Real

section number_field_zeta_condition

variable {F : Type} [Field F] [NumberField F]

private lemma real_cast_finrank_rat_pos_1 : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma ht_nonneg_of_number_field (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private lemma log_height_eq_finrank_mul_height_1 (z : F) : logHeight₁ z = finrank ℚ F * ht z := by
  unfold ht
  field_simp [(real_cast_finrank_rat_pos_1 (F := F)).ne']

private lemma ht_pow (z : F) (n : ℕ) : ht (z ^ n) = n * ht z := by
  unfold ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma height_axioms_inv (z : F) : ht z⁻¹ = ht z := by
  unfold ht
  rw [logHeight₁_inv]

private lemma height_mul_le_2 (z w : F) : ht (z * w) ≤ ht z + ht w := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le z w

private lemma height_sub_le_1 (z w : F) : ht (z - w) ≤ log 2 + ht z + ht w := by
  have hD := real_cast_finrank_rat_pos_1 (F := F)
  have h := logHeight₁_sub_le z w
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [show log 2 + logHeight₁ z / finrank ℚ F + logHeight₁ w / finrank ℚ F =
      (finrank ℚ F * log 2 + logHeight₁ z + logHeight₁ w) / finrank ℚ F by
    field_simp]
  gcongr

private lemma mul_height_le_height_add_height_mul_pow {a x : F} (ha : a ≠ 0) (n : ℕ) :
    n * ht x ≤ ht a + ht (a * x ^ n) := by
  have hx : x ^ n = a⁻¹ * (a * x ^ n) := by field_simp
  have h := height_mul_le_2 a⁻¹ (a * x ^ n)
  rw [← hx, ht_pow, height_axioms_inv] at h
  exact h

private lemma mul_height_le_of_sum_powers_eq_one {a b x y : F} (hb : b ≠ 0) {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) :
    n * ht y ≤ log 2 + ht b + ht (a * x ^ n) := by
  have hy : y ^ n = b⁻¹ * (1 - a * x ^ n) := by
    rw [← heq]
    field_simp
    ring
  have h₁ := height_mul_le_2 b⁻¹ (1 - a * x ^ n)
  have h₂ := height_sub_le_1 (1 : F) (a * x ^ n)
  have h₃ : ht (1 : F) = 0 := by
    unfold ht
    rw [logHeight₁_one, zero_div]
  rw [← hy, ht_pow, height_axioms_inv] at h₁
  linarith

private lemma exists_nonunit_of_valuation_obstruction [DecidableEq F] {a b x y : F} {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : v.valuation F (a * x ^ n) ≠ 1 ∨ v.valuation F (a * x ^ n - 1) ≠ 1) :
    ∃ z ∈ ({a, b, x, y} : Finset F), v.valuation F z ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h₁ : a * x ^ n - 1 = -(b * y ^ n) := by linear_combination heq
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hcon
  obtain ⟨hva, hvb, hvx, hvy⟩ := hcon
  rcases wed_100 with wed_100 | wed_100
  · exact wed_100 (by rw [map_mul, map_pow, hva, hvx, one_pow, one_mul])
  · exact wed_100 (by rw [h₁, Valuation.map_neg, map_mul, map_pow, hvb, hvy, one_pow, one_mul])

omit [Field F] [NumberField F] in
private lemma sum_insert_le [DecidableEq F] {f : F → ℝ} (hf : ∀ z, 0 ≤ f z)
    (a : F) (s : Finset F) : ∑ z ∈ insert a s, f z ≤ f a + ∑ z ∈ s, f z := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

private lemma sum_height_le_card_mul [DecidableEq F] (a b x y : F) :
    ∑ z ∈ ({a, b, x, y} : Finset F), ht z ≤ ht a + ht b + ht x + ht y := by
  calc ∑ z ∈ ({a, b, x, y} : Finset F), ht z
      ≤ ht a + ∑ z ∈ ({b, x, y} : Finset F), ht z := sum_insert_le ht_nonneg_of_number_field _ _
    _ ≤ ht a + (ht b + ∑ z ∈ ({x, y} : Finset F), ht z) := by
        gcongr
        exact sum_insert_le ht_nonneg_of_number_field _ _
    _ ≤ ht a + (ht b + (ht x + ht y)) := by
        gcongr
        exact (sum_insert_le ht_nonneg_of_number_field _ _).trans_eq (by rw [Finset.sum_singleton])
    _ = ht a + ht b + ht x + ht y := by ring

end number_field_zeta_condition

private lemma false_of_large_exponent_height_bound {n K c s h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hh : c ≤ h) (hn : (K / c + K + 1) * (1 + s) ≤ n) (hb : n * h ≤ K * (1 + s + h)) :
    False := by
  have hq : K / c * c = K := div_mul_cancel₀ K hc.ne'
  have tan_101 : 0 ≤ K / c := div_nonneg hK hc.le
  have h₁ : K / c * (1 + s) + 1 ≤ n - K := by linarith [mul_nonneg hK hs]
  have h₂ : (K / c * (1 + s) + 1) * c ≤ (n - K) * h :=
    mul_le_mul h₁ hh hc.le (by linarith [mul_nonneg tan_101 hs])
  have h₃ : (K / c * (1 + s) + 1) * c = K * (1 + s) + c := by
    rw [add_mul, mul_comm (K / c) (1 + s), mul_assoc, hq]
    ring
  linarith

private lemma cast_degree_sum (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (combined_degree_bound A C d : ℝ) = ∑ e ∈ Finset.range (d + 1), ((A e 0 : ℝ) + C e) := by
  unfold combined_degree_bound
  push_cast
  rfl

private lemma cast_intermediate_field_bound (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (quadratic_combined_degree_bound A C d : ℝ) =
      2 * (5 + combined_degree_bound A C d + combined_degree_bound A C d * combined_degree_bound A C d * d) := by
  unfold quadratic_combined_degree_bound
  push_cast
  ring

private lemma cast_scaled_field_bound (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) :
    (degree_majorant_1 A C g d : ℝ) =
      (quadratic_combined_degree_bound A C d : ℝ) / (1 / (g d : ℝ)) + quadratic_combined_degree_bound A C d + 1 := by
  unfold degree_majorant_1
  push_cast
  rw [one_div, div_inv_eq_mul]

theorem number_field_extension_criterion_9 : subfield_constant_of_extension_growth := by
  intro A C g hg hS h_le_7493 h_le_527 hA d
  classical
  set c : ℝ := 1 / (g d : ℝ) with h_arg_3144
  have hc : 0 < c := by
    rw [h_arg_3144]
    have : (0 : ℝ) < g d := by exact_mod_cast hg d
    positivity
  set M : ℝ := (combined_degree_bound A C d : ℝ) with hM
  have first_period_eq : 0 ≤ M := Nat.cast_nonneg _
  set K : ℝ := (quadratic_combined_degree_bound A C d : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKM : K = 2 * (5 + M + M * M * d) := cast_intermediate_field_bound A C d
  intro F _ _ hd a b x y hgen ha hb n hn heq
  rw [cast_scaled_field_bound] at hn
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hxy, hfin⟩ := hcon
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  set e := finrank ℚ F with he
  have hD : (0 : ℝ) < e := real_cast_finrank_rat_pos_1
  have hD1 : (1 : ℝ) ≤ e := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_le_2598 : (e : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : e ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have h_loc_6107 : (A e 0 : ℝ) + C e ≤ M := by
    rw [hM, cast_degree_sum]
    exact Finset.single_le_sum (f := fun e' ↦ (A e' 0 : ℝ) + C e')
      (fun e' _ ↦ by positivity) hmem
  have h_mem_1466 : (A e 0 : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (C e) : (0 : ℝ) ≤ C e)]
  have h_loc_15807 : (C e : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (A e 0) : (0 : ℝ) ≤ A e 0)]
  have h_loc_20700 := ht_nonneg_of_number_field a
  have h_loc_13043 := ht_nonneg_of_number_field b
  have hhx := ht_nonneg_of_number_field x
  have hhy := ht_nonneg_of_number_field y
  set hsum := ht a + ht b + ht x + ht y with h_arg_7286
  have h_loc_544 : 0 ≤ hsum := by positivity
  set t := a * x ^ n with h_arg_6956
  have exc_101 : t ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx0)
  have mem_base_of_mem_dvr_localizations : t ≠ 1 := by
    intro h₁
    have : b * y ^ n = 0 := by linear_combination heq - h₁
    exact mul_ne_zero hb (pow_ne_zero _ hy0) this
  have h_loc_6105 : logarithmicRadical_1 t ≤ 2 * hsum := by
    have h₁ := hS F {a, b, x, y} t
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> rw [h] <;> assumption)
      exc_101 mem_base_of_mem_dvr_localizations (fun v wed_100 ↦ exists_nonunit_of_valuation_obstruction heq v wed_100)
    linarith [sum_height_le_card_mul a b x y]
  have hdisc : log |(discr F : ℝ)| ≤ M * (d * (1 + hsum)) := by
    have blo_104 : (1 : ℝ) ≤ 1 + e * hsum := le_add_of_nonneg_right (mul_nonneg hD.le h_loc_544)
    have h₁ := h_le_7493 e F rfl {a, b, x, y} (1 + e * hsum) blo_104
      (fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [log_height_eq_finrank_mul_height_1]
        have hz' : ht z ≤ hsum := by
          rcases hz with h | h | h | h <;> rw [h] <;> linarith
        have := mul_le_mul_of_nonneg_left hz' hD.le
        linarith) hgen
    have h₂ : (C e : ℝ) * (1 + e * hsum) ≤ M * (1 + e * hsum) :=
      mul_le_mul_of_nonneg_right h_loc_15807 (by linarith)
    have h₃ : 1 + e * hsum ≤ d * (1 + hsum) := by
      have := mul_le_mul_of_nonneg_right h_le_2598 h_loc_544
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ first_period_eq
    linarith
  have h_loc_359 : 0 ≤ log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hat : ht t ≤ 4 * hsum + M + M * M * d * (1 + hsum) := by
    have h₁ := hA e 0 F rfl t exc_101 mem_base_of_mem_dvr_localizations
    rw [Nat.cast_zero, zero_add, div_one] at h₁
    have h₂ : (A e 0 : ℝ) * (1 + log |(discr F : ℝ)|) ≤ M * (1 + M * (d * (1 + hsum))) := by
      gcongr
    linarith
  have h_loc_5194 : log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hnx := mul_height_le_height_add_height_mul_pow ha n (x := x)
  have hny := mul_height_le_of_sum_powers_eq_one hb heq
  have h_le_6980 : 0 ≤ M * hsum := mul_nonneg first_period_eq h_loc_544
  have h_le_5275 : 0 ≤ M * M * d := by positivity
  have hK2 : K / 2 * (1 + hsum) =
      5 + 5 * hsum + M + M * hsum + M * M * d + M * M * d * hsum := by
    rw [hKM]
    ring
  have hbx : (n : ℝ) * ht x ≤ K / 2 * (1 + hsum) := by linarith
  have hby : (n : ℝ) * ht y ≤ K / 2 * (1 + hsum) := by linarith
  set h := max (ht x) (ht y) with hh
  have hch : c ≤ h := by
    rcases not_and_or.mp hfin with hfx | hfy
    · exact (h_le_527 d F hd x hx0 hfx).trans (le_max_left _ _)
    · exact (h_le_527 d F hd y hy0 hfy).trans (le_max_right _ _)
  have hbound : (n : ℝ) * h ≤ K * (1 + (ht a + ht b) + h) := by
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxh : ht x ≤ h := le_max_left _ _
    have hyh : ht y ≤ h := le_max_right _ _
    have hmax : (n : ℝ) * h = max ((n : ℝ) * ht x) ((n : ℝ) * ht y) := by
      rw [hh, mul_max_of_nonneg _ _ form_nonneg_of_mem]
    have hKx := mul_le_mul_of_nonneg_left hxh hK0
    have h_loc_4297 := mul_le_mul_of_nonneg_left hyh hK0
    have h_loc_1259 := mul_nonneg hK0 (add_nonneg h_loc_20700 h_loc_13043)
    rw [hmax]
    apply max_le <;> linarith
  refine false_of_large_exponent_height_bound hc hK0 (add_nonneg h_loc_20700 h_loc_13043) hch ?_ hbound
  calc (K / c + K + 1) * (1 + (ht a + ht b)) = (K / c + K + 1) * (1 + ht a + ht b) := by ring
    _ ≤ n := hn

end Corollaries_1

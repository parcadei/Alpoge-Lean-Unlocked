import Mathlib

noncomputable section

open PowerSeries Finset

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.AbsoluteValueSum_1

section

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {r : ℝ}

variable (v) in
private def truncated_series_seminorm (r : ℝ) (W : ℕ) (q : PowerSeries E) : ℝ :=
  ∑ k ∈ range (W + 1), v (coeff k q) * r ^ k

private theorem power_series_bound_nonneg (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) : 0 ≤ truncated_series_seminorm v r W q :=
  sum_nonneg fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem coeff_mul_pow_le_truncated_seminorm (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries E) :
    v (coeff k q) * r ^ k ≤ truncated_series_seminorm v r W q :=
  single_le_sum (f := fun k => v (coeff k q) * r ^ k) (fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

private theorem truncated_seminorm_mono (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries E) :
    truncated_series_seminorm v r W q ≤ truncated_series_seminorm v r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem truncated_seminorm_triangle_inequality (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    truncated_series_seminorm v r W (p + q) ≤ truncated_series_seminorm v r W p + truncated_series_seminorm v r W q := by
  unfold truncated_series_seminorm
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (pow_nonneg hr k)

private theorem truncated_seminorm_neg (W : ℕ) (q : PowerSeries E) : truncated_series_seminorm v r W (-q) = truncated_series_seminorm v r W q := by
  unfold truncated_series_seminorm
  simp only [map_neg, AbsoluteValue.map_neg]

private theorem truncated_seminorm_sub_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    truncated_series_seminorm v r W (p - q) ≤ truncated_series_seminorm v r W p + truncated_series_seminorm v r W q := by
  rw [sub_eq_add_neg, ← truncated_seminorm_neg (q := q)]
  exact truncated_seminorm_triangle_inequality hr W p (-q)

private theorem truncated_seminorm_const_mul (W : ℕ) (c : E) (q : PowerSeries E) :
    truncated_series_seminorm v r W (C c * q) = v c * truncated_series_seminorm v r W q := by
  unfold truncated_series_seminorm
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

private theorem truncated_seminorm_sum_le (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries E) :
    truncated_series_seminorm v r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, truncated_series_seminorm v r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncated_series_seminorm]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (truncated_seminorm_triangle_inequality hr W _ _).trans (add_le_add_right ih _)

private theorem truncated_seminorm_one (W : ℕ) : truncated_series_seminorm v r W 1 = 1 := by
  unfold truncated_series_seminorm
  rw [sum_range_succ']
  simp [coeff_one]

private theorem truncated_seminorm_mul_variable (W : ℕ) (q : PowerSeries E) :
    truncated_series_seminorm v r (W + 1) (X * q) = r * truncated_series_seminorm v r W q := by
  unfold truncated_series_seminorm
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem truncated_seminorm_zero_mul_indeterminate (q : PowerSeries E) : truncated_series_seminorm v r 0 (X * q) = 0 := by
  simp [truncated_series_seminorm, coeff_zero_X_mul]

private theorem truncated_seminorm_x_mul_le (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) :
    truncated_series_seminorm v r W (X * q) ≤ r * truncated_series_seminorm v r W q := by
  cases W with
  | zero => rw [truncated_seminorm_zero_mul_indeterminate]; exact mul_nonneg hr (power_series_bound_nonneg hr _ _)
  | succ W =>
    rw [truncated_seminorm_mul_variable]
    exact mul_le_mul_of_nonneg_left (truncated_seminorm_mono hr (by omega) q) hr

private theorem seminorm_x_pow_mul_le (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries E) :
    truncated_series_seminorm v r W (X ^ j * q) ≤ r ^ j * truncated_series_seminorm v r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (truncated_seminorm_x_mul_le hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

private theorem truncated_seminorm_x_pow_mul_le (hr : 0 ≤ r) (W : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries E) :
    truncated_series_seminorm v r (W + 1) (X ^ j * q) ≤ r ^ j * truncated_series_seminorm v r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, truncated_seminorm_mul_variable, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (seminorm_x_pow_mul_le hr W i q) hr

private theorem truncated_seminorm_mul_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    truncated_series_seminorm v r W (p * q) ≤ truncated_series_seminorm v r W p * truncated_series_seminorm v r W q := by
  unfold truncated_series_seminorm
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (v (coeff i p) * r ^ i) * (v (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (v.nonneg _) (pow_nonneg hr i)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j))
  calc ∑ k ∈ range (W + 1), v (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (v.sum_le _ _) (pow_nonneg hr k)).trans (le_of_eq ?_)
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, map_mul, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

private theorem truncated_seminorm_mul_succ_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : truncated_series_seminorm v r (W + 1) (p * q) ≤ truncated_series_seminorm v r W p * truncated_series_seminorm v r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, truncated_seminorm_mul_variable]
  cases W with
  | zero => rw [truncated_seminorm_zero_mul_indeterminate, truncated_seminorm_zero_mul_indeterminate]; simp
  | succ W =>
    rw [truncated_seminorm_mul_variable, truncated_seminorm_mul_variable, truncated_seminorm_mul_variable]
    calc r * (r * truncated_series_seminorm v r W (p' * q'))
        ≤ r * (r * (truncated_series_seminorm v r W p' * truncated_series_seminorm v r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (truncated_seminorm_mul_le hr W p' q') hr) hr
      _ = r * truncated_series_seminorm v r W p' * (r * truncated_series_seminorm v r W q') := by ring

private theorem truncated_seminorm_pow_le (hr : 0 ≤ r) (W n : ℕ) (p : PowerSeries E) :
    truncated_series_seminorm v r W (p ^ n) ≤ truncated_series_seminorm v r W p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, truncated_seminorm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (truncated_seminorm_mul_le hr W _ _).trans
      (mul_le_mul_of_nonneg_right ih (power_series_bound_nonneg hr W p))

private theorem seminorm_mul_sub_one_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} {x y : ℝ}
    (hp : truncated_series_seminorm v r W (p - 1) ≤ x) (hq : truncated_series_seminorm v r W (q - 1) ≤ y) :
    truncated_series_seminorm v r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := power_series_bound_nonneg (v := v) hr W (p - 1)
  have h0q := power_series_bound_nonneg (v := v) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc truncated_series_seminorm v r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ truncated_series_seminorm v r W (p - 1) * truncated_series_seminorm v r W (q - 1) + truncated_series_seminorm v r W (p - 1)
          + truncated_series_seminorm v r W (q - 1) :=
        (truncated_seminorm_triangle_inequality hr W _ _).trans (add_le_add_left ((truncated_seminorm_triangle_inequality hr W _ _).trans
          (add_le_add_left (truncated_seminorm_mul_le hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

private theorem one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ x * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

private theorem seminorm_pow_sub_one_le (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries E} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hp : truncated_series_seminorm v r W (p - 1) ≤ x) (n : ℕ) : truncated_series_seminorm v r W (p ^ n - 1) ≤ x * 2 ^ n := by
  have key : truncated_series_seminorm v r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
    induction n with
    | zero => simp [truncated_series_seminorm]
    | succ n ih =>
      rw [pow_succ]
      exact (seminorm_mul_sub_one_le hr W ih hp).trans (le_of_eq (by ring))
  have := one_add_pow_sub_one_le hx0 hx1 n
  nlinarith

private theorem truncated_seminorm_sub_one_le {q : PowerSeries E} (hq : constantCoeff q = 1) {B c : ℝ}
    (hB : 0 < B) (hc : 2 ≤ c) (W : ℕ) (h_loc_18040 : ∀ k ≤ W, v (coeff k q) ≤ B ^ k) :
    truncated_series_seminorm v (1 / (B * c)) W (q - 1) ≤ 2 / c := by
  have hc0 : 0 < c := by linarith
  unfold truncated_series_seminorm
  rw [sum_range_succ']
  have h0 : coeff 0 (q - 1) = 0 := by simp [hq]
  rw [h0, map_zero, zero_mul, add_zero]
  calc ∑ k ∈ range W, v (coeff (k + 1) (q - 1)) * (1 / (B * c)) ^ (k + 1)
      ≤ ∑ k ∈ range W, (1 / c) * (1 / 2) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ W := mem_range.mp hk
        simp only [map_sub, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        calc v (coeff (k + 1) q) * (1 / (B * c)) ^ (k + 1) ≤ B ^ (k + 1) * (1 / (B * c)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (h_loc_18040 _ hk') (by positivity)
          _ = (1 / c) * (1 / c) ^ k := by rw [← mul_pow, ← pow_succ']; congr 1; field_simp
          _ ≤ (1 / c) * (1 / 2) ^ k := by
              gcongr
    _ = (1 / c) * ∑ k ∈ range W, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (1 / c) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le W) (by positivity)
    _ = 2 / c := by ring

end

private theorem power_series_coeff_estimate {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (h_mem_1528 : PowerSeries.constantCoeff Y = 1) (h_diff : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (int_109 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k) (ha : 1 ≤ a) :
    ∑ i ∈ L, v (h i) * (1 / (B * (8 * 2 ^ a * 2 ^ b))) ^ w i ≤ 1 := by
  classical
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have height_pair_one : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  set c0 : ℝ := 8 * t * u with hc0
  have h_le_6229 : 2 ≤ c0 := by nlinarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  have h_lt_505 : 0 ≤ ρ := by positivity
  have h_loc_5409 : truncated_series_seminorm v ρ (a * b) (Y - 1) ≤ 2 / c0 :=
    truncated_seminorm_sub_one_le h_mem_1528 hB h_le_6229 (a * b) fun k _ => hY k
  have h_loc_20193 : truncated_series_seminorm v ρ (a * b) (Z - 1) ≤ 2 / c0 :=
    truncated_seminorm_sub_one_le h_diff hB h_le_6229 (a * b) int_109
  have uniformizer_ne_zero_1 : 0 ≤ 2 / c0 := by positivity
  have h_loc_6046 : 2 / c0 ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_6229
  have hxu : 2 / c0 * u = 1 / (4 * t) := by rw [hc0]; field_simp; ring
  have hxt : 2 / c0 * t = 1 / (4 * u) := by rw [hc0]; field_simp; ring
  have h_le_3820 : 1 / (4 * t) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_le_3212 : 1 / (4 * u) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_le_854 : truncated_series_seminorm v ρ (a * b) (Y ^ b - 1) ≤ 2 / c0 * u :=
    seminorm_pow_sub_one_le h_lt_505 (a * b) uniformizer_ne_zero_1 h_loc_6046 h_loc_5409 b
  have h_mem_1674 : truncated_series_seminorm v ρ (a * b) (Z ^ a - 1) ≤ 2 / c0 * t :=
    seminorm_pow_sub_one_le h_lt_505 (a * b) uniformizer_ne_zero_1 h_loc_6046 h_loc_20193 a
  have hP : ∀ i ∈ L, truncated_series_seminorm v ρ (a * b) (Y ^ e i * Z ^ f i - 1) ≤ 1 / 2 := by
    intro i hi
    have h1 := seminorm_pow_sub_one_le h_lt_505 (a * b) uniformizer_ne_zero_1 h_loc_6046 h_loc_5409 (e i)
    have h2 := seminorm_pow_sub_one_le h_lt_505 (a * b) uniformizer_ne_zero_1 h_loc_6046 h_loc_20193 (f i)
    have lie_bracket_eq_zero_of_ne : (2 : ℝ) ^ e i ≤ u := pow_le_pow_right₀ (by norm_num) (he i hi)
    have hf' : (2 : ℝ) ^ f i ≤ t := pow_le_pow_right₀ (by norm_num) (hf i hi)
    have hx1 : 2 / c0 * 2 ^ e i ≤ 1 / 8 := by
      calc 2 / c0 * 2 ^ e i ≤ 2 / c0 * u := mul_le_mul_of_nonneg_left lie_bracket_eq_zero_of_ne uniformizer_ne_zero_1
        _ ≤ 1 / 8 := by rw [hxu]; exact h_le_3820
    have hx2 : 2 / c0 * 2 ^ f i ≤ 1 / 4 := by
      calc 2 / c0 * 2 ^ f i ≤ 2 / c0 * t := mul_le_mul_of_nonneg_left hf' uniformizer_ne_zero_1
        _ ≤ 1 / 4 := by rw [hxt]; exact h_le_3212
    have h_loc_3325 : 0 ≤ 2 / c0 * 2 ^ e i := by positivity
    have h_mem_288 : 0 ≤ 2 / c0 * 2 ^ f i := by positivity
    refine (seminorm_mul_sub_one_le h_lt_505 (a * b) h1 h2).trans ?_
    nlinarith
  set S := ∑ i ∈ L, v (h i) * ρ ^ w i with hS
  set Φ : PowerSeries E := ∑ i ∈ L, C (h i) * X ^ w i with hΦ
  set D : PowerSeries E := ∑ i ∈ L, C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1)) with hD
  have h_mem_943 : Φ = (Y ^ b - 1) - (Z ^ a - 1) - D := by
    have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i = Φ + D := by
      rw [hΦ, hD, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linear_combination hrel - hsplit
  have hcoeff : ∀ i ∈ L, coeff (w i) Φ = h i := by
    intro i hi
    rw [hΦ, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (hinj hj hi heq.symm) hji
    · intro hi'
      exact absurd hi hi'
  have h_mem_896 : S ≤ truncated_series_seminorm v ρ (a * b) Φ := by
    calc S = ∑ i ∈ L, v (coeff (w i) Φ) * ρ ^ w i := sum_congr rfl fun i hi => by rw [hcoeff i hi]
      _ = ∑ k ∈ L.image w, v (coeff k Φ) * ρ ^ k := (sum_image (f := fun k => v (coeff k Φ) * ρ ^ k) fun x hx y hy hxy => hinj hx hy hxy).symm
      _ ≤ truncated_series_seminorm v ρ (a * b) Φ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg h_lt_505 k)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by have := (hw i hi).2; omega)
  have h_le_3096 : truncated_series_seminorm v ρ (a * b) D ≤ S / 2 := by
    calc truncated_series_seminorm v ρ (a * b) D
        ≤ ∑ i ∈ L, truncated_series_seminorm v ρ (a * b) (C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1))) :=
          truncated_seminorm_sum_le h_lt_505 _ _ _
      _ ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (1 / 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [truncated_seminorm_const_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact (seminorm_x_pow_mul_le h_lt_505 _ _ _).trans
            (mul_le_mul_of_nonneg_left (hP i hi) (pow_nonneg h_lt_505 _))
      _ = S / 2 := by rw [hS, ← sum_mul]; ring
  have h_le_8716 : truncated_series_seminorm v ρ (a * b) Φ ≤ 2 / c0 * u + 2 / c0 * t + S / 2 := by
    rw [h_mem_943]
    refine (truncated_seminorm_sub_le h_lt_505 _ _ _).trans ?_
    have := truncated_seminorm_sub_le (v := v) h_lt_505 (a * b) (Y ^ b - 1) (Z ^ a - 1)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg h_lt_505 _)
  linarith

theorem weighted_series_bound {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (h_mem_1528 : PowerSeries.constantCoeff Y = 1) (h_diff : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (int_109 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (hva : 1 ≤ v a) (k : ℕ) : v (PowerSeries.coeff k Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ k := by
  classical
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      norm_num at hva
    · exact h0
  have hS := power_series_coeff_estimate v L h w e f a b Y Z B h_mem_1528 h_diff hrel hw hinj he hf hB hY int_109 ha
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have height_pair_one : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hat : (a : ℝ) ≤ t := by
    rw [ht]
    exact_mod_cast (Nat.lt_two_pow_self).le
  set c0 : ℝ := 8 * t * u with hc0
  set c1 : ℝ := 64 * t ^ 4 * u ^ 2 with hc1
  have h_ne_zero_1003 : (2 : ℝ) ^ (4 * a + 2 * b + 6) = c1 := by
    rw [hc1, ht, hu, pow_add, pow_add, pow_mul', pow_mul']
    norm_num
    ring
  have h_le_7660 : 2 ≤ c1 := by
    have h1 : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h3 : 1 ≤ t ^ 4 * u ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hc1]
    linarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  set r : ℝ := 1 / (B * c1) with hr
  have h_lt_505 : 0 ≤ ρ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have h_ne_zero_1002 : c0 ≠ 0 := by positivity
  have h_ne_zero_924 : c1 ≠ 0 := by positivity
  have h_exists_12 : B ≠ 0 := hB.ne'
  have h_lt_894 : r = ρ * (c0 / c1) := by
    rw [hr, hρ]
    field_simp
  have tan_101 : 0 ≤ c0 / c1 := by positivity
  have tangent_size_one_of_height_axioms : c0 / c1 ≤ 1 := by
    rw [div_le_one (by positivity), hc0, hc1]
    have h1 : 1 ≤ t ^ 3 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hu1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * t * u)
    nlinarith
  have hH : ∑ i ∈ L, v (h i) * r ^ w i ≤ c0 / c1 := by
    calc ∑ i ∈ L, v (h i) * r ^ w i ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (c0 / c1) := by
          refine sum_le_sum fun i hi => ?_
          rw [h_lt_894, mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one tan_101 tangent_size_one_of_height_axioms (by have := (hw i hi).1; omega))
            (pow_nonneg h_lt_505 _)
      _ = (∑ i ∈ L, v (h i) * ρ ^ w i) * (c0 / c1) := by rw [sum_mul]
      _ ≤ 1 * (c0 / c1) := mul_le_mul_of_nonneg_right hS tan_101
      _ = c0 / c1 := one_mul _
  have uniformizer_ne_zero_1 : 0 ≤ 2 / c1 := by positivity
  have h_loc_6046 : 2 / c1 ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_7660
  have h_loc_23723 : ∀ W, truncated_series_seminorm v r W (Y - 1) ≤ 2 / c1 := fun W =>
    truncated_seminorm_sub_one_le h_mem_1528 hB h_le_7660 W fun k _ => hY k
  set δ : PowerSeries E := Z - 1 with hδ
  set T : PowerSeries E := ∑ j ∈ range a, (Z ^ j - 1) with hT
  have prime_bound_le : constantCoeff δ = 0 := by rw [hδ, map_sub, h_diff, map_one, sub_self]
  have adj_101 : constantCoeff T = 0 := by
    rw [hT, map_sum]
    exact sum_eq_zero fun j _ => by rw [map_sub, map_pow, h_diff, one_pow, map_one, sub_self]
  have local_valuation_transfer_of_variable_family : C (a : E) * δ = (Y ^ b - 1) - δ * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg : (∑ j ∈ range a, Z ^ j) * (Z - 1) = Z ^ a - 1 := geom_sum_mul Z a
    have h_le_4924 : ∑ j ∈ range a, Z ^ j = T + C (a : E) := by
      rw [hT, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
      ring
    rw [h_le_4924] at hg
    linear_combination hg + hrel
  set η : ℝ := 1 / (2 * t ^ 2) with hη
  have hlt_103 : 0 ≤ η := by positivity
  have h_lt_556 : η * t ^ 2 = 1 / 2 := by rw [hη]; field_simp
  have h_le_3447 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith
  have hind : ∀ W, truncated_series_seminorm v r W δ ≤ η := by
    intro W
    induction W with
    | zero =>
      have : truncated_series_seminorm v r 0 δ = 0 := by simp [truncated_series_seminorm, prime_bound_le]
      rw [this]
      exact hlt_103
    | succ W ih =>
      have h_loc_15266 : truncated_series_seminorm v r W T ≤ a * (η * t) := by
        refine (truncated_seminorm_sum_le hr0 W _ _).trans ?_
        calc ∑ j ∈ range a, truncated_series_seminorm v r W (Z ^ j - 1) ≤ ∑ j ∈ range a, η * t := by
              refine sum_le_sum fun j hj => ?_
              refine (seminorm_pow_sub_one_le hr0 W hlt_103 h_le_3447 ih j).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ hlt_103
              exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le
          _ = a * (η * t) := by rw [sum_const, card_range, nsmul_eq_mul]
      have h_mem_2306 : truncated_series_seminorm v r (W + 1) (δ * T) ≤ η * (a * (η * t)) :=
        (truncated_seminorm_mul_succ_le hr0 W prime_bound_le adj_101).trans
          (mul_le_mul ih h_loc_15266 (power_series_bound_nonneg hr0 W T) hlt_103)
      have h_le_854 : truncated_series_seminorm v r (W + 1) (Y ^ b - 1) ≤ 2 / c1 * u :=
        seminorm_pow_sub_one_le hr0 (W + 1) uniformizer_ne_zero_1 h_loc_6046 (h_loc_23723 (W + 1)) b
      have hYW : truncated_series_seminorm v r W Y ≤ 2 := by
        have := truncated_seminorm_triangle_inequality (v := v) hr0 W (Y - 1) 1
        rw [sub_add_cancel, truncated_seminorm_one] at this
        linarith [h_loc_23723 W]
      have hZW : truncated_series_seminorm v r W Z ≤ 2 := by
        have := truncated_seminorm_triangle_inequality (v := v) hr0 W δ 1
        rw [hδ, sub_add_cancel, truncated_seminorm_one] at this
        linarith
      have hsum : truncated_series_seminorm v r (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
          ≤ c0 / c1 * (u * t) := by
        refine (truncated_seminorm_sum_le hr0 _ _ _).trans ?_
        calc ∑ i ∈ L, truncated_series_seminorm v r (W + 1) (C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
            ≤ ∑ i ∈ L, v (h i) * r ^ w i * (u * t) := by
              refine sum_le_sum fun i hi => ?_
              rw [show C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) by ring,
                truncated_seminorm_const_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
              refine (truncated_seminorm_x_pow_mul_le hr0 W (hw i hi).1 _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
              have h_diff_28 : truncated_series_seminorm v r W (Y ^ e i) ≤ u :=
                (truncated_seminorm_pow_le hr0 W _ _).trans ((pow_le_pow_left₀ (power_series_bound_nonneg hr0 W Y) hYW _).trans
                  (pow_le_pow_right₀ (by norm_num) (he i hi)))
              have h_loc_4560 : truncated_series_seminorm v r W (Z ^ f i) ≤ t :=
                (truncated_seminorm_pow_le hr0 W _ _).trans ((pow_le_pow_left₀ (power_series_bound_nonneg hr0 W Z) hZW _).trans
                  (pow_le_pow_right₀ (by norm_num) (hf i hi)))
              exact (truncated_seminorm_mul_le hr0 W _ _).trans
                (mul_le_mul h_diff_28 h_loc_4560 (power_series_bound_nonneg hr0 W _) (by linarith))
          _ = (∑ i ∈ L, v (h i) * r ^ w i) * (u * t) := by rw [sum_mul]
          _ ≤ c0 / c1 * (u * t) := mul_le_mul_of_nonneg_right hH (by positivity)
      have h_loc_3471 : v (a : E) * truncated_series_seminorm v r (W + 1) δ ≤ 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) := by
        rw [← truncated_seminorm_const_mul, local_valuation_transfer_of_variable_family]
        have h1 := truncated_seminorm_sub_le (v := v) hr0 (W + 1) (Y ^ b - 1 - δ * T)
          (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
        have h2 := truncated_seminorm_sub_le (v := v) hr0 (W + 1) (Y ^ b - 1) (δ * T)
        linarith
      have e1 : 2 / c1 * u = η * (1 / (16 * t ^ 2 * u)) := by rw [hη, hc1]; field_simp; ring
      have e2 : c0 / c1 * (u * t) = η / 4 := by rw [hη, hc0, hc1]; field_simp; ring
      have spe_100 : η * (a * (η * t)) ≤ η / 2 := by
        have h1 : η * (a * (η * t)) ≤ η * (t * (η * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hat (by positivity)) hlt_103
        have h2 : η * (t * (η * t)) = η * (η * t ^ 2) := by ring
        rw [h2, h_lt_556] at h1
        linarith
      have finite_prime_condition_of_max_valuation_diff : 1 / (16 * t ^ 2 * u) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hnum : 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) ≤ η := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff hlt_103
        linarith
      have h_loc_17843 := power_series_bound_nonneg (v := v) hr0 (W + 1) δ
      have hle := le_mul_of_one_le_left h_loc_17843 hva
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_zero_eq_constantCoeff_apply, h_diff]
  · have h_loc_24255 : coeff k Z = coeff k δ := by
      rw [hδ, map_sub, coeff_one]
      simp [hk.ne']
    have h1 : v (coeff k Z) * r ^ k ≤ 1 := by
      rw [h_loc_24255]
      exact ((coeff_mul_pow_le_truncated_seminorm hr0 le_rfl δ).trans (hind k)).trans h_le_3447
    rw [h_ne_zero_1003]
    rw [hr, one_div_pow, mul_one_div, div_le_one (by positivity)] at h1
    exact h1

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.AbsoluteValueSum_1

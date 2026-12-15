import Mathlib

noncomputable section

open PowerSeries Finset

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PowerSeriesSeminorm

variable {R : Type} [CommRing R] (ν : RingSeminorm R) {r : ℝ}

def triple_coordinate_term (r : ℝ) (N : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (N + 1), ν (coeff k q) * r ^ k

private theorem seminorm_sum_le {ι : Type} (s : Finset ι) (f : ι → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

theorem triple_coordinate_term_nonneg (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) : 0 ≤ triple_coordinate_term ν r N q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem weighted_coeff_le_truncated_norm (hr : 0 ≤ r) {N k : ℕ} (hk : k ≤ N) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ triple_coordinate_term ν r N q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem truncated_norm_mono (hr : 0 ≤ r) {N N' : ℕ} (h : N ≤ N') (q : PowerSeries R) :
    triple_coordinate_term ν r N q ≤ triple_coordinate_term ν r N' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem triple_coordinate_term_subadditive (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    triple_coordinate_term ν r N (p + q) ≤ triple_coordinate_term ν r N p + triple_coordinate_term ν r N q := by
  unfold triple_coordinate_term
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem truncated_norm_neg (N : ℕ) (q : PowerSeries R) : triple_coordinate_term ν r N (-q) = triple_coordinate_term ν r N q := by
  unfold triple_coordinate_term
  simp only [map_neg, map_neg_eq_map]

theorem series_bound_sub_le (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    triple_coordinate_term ν r N (p - q) ≤ triple_coordinate_term ν r N p + triple_coordinate_term ν r N q := by
  rw [sub_eq_add_neg, ← truncated_norm_neg ν (q := q)]
  exact triple_coordinate_term_subadditive ν hr N p (-q)

theorem series_bound_const_mul_le (hr : 0 ≤ r) (N : ℕ) (c : R) (q : PowerSeries R) :
    triple_coordinate_term ν r N (C c * q) ≤ ν c * triple_coordinate_term ν r N q := by
  unfold triple_coordinate_term
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem series_bound_sum_le (hr : 0 ≤ r) (N : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    triple_coordinate_term ν r N (∑ i ∈ s, p i) ≤ ∑ i ∈ s, triple_coordinate_term ν r N (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [triple_coordinate_term]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (triple_coordinate_term_subadditive ν hr N _ _).trans (add_le_add le_rfl ih)

theorem truncated_norm_one_le (hν : ν 1 ≤ 1) (N : ℕ) : triple_coordinate_term ν r N 1 ≤ 1 := by
  unfold triple_coordinate_term
  rw [sum_range_succ']
  simp only [coeff_one, pow_zero, mul_one, ite_true]
  rw [sum_eq_zero fun k _ => by simp]
  simpa using hν

theorem triple_coordinate_succ_mul_variable (N : ℕ) (q : PowerSeries R) :
    triple_coordinate_term ν r (N + 1) (X * q) = r * triple_coordinate_term ν r N q := by
  unfold triple_coordinate_term
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem truncated_norm_zero_of_x_mul (q : PowerSeries R) : triple_coordinate_term ν r 0 (X * q) = 0 := by
  simp [triple_coordinate_term, coeff_zero_X_mul]

theorem truncated_norm_x_mul_le (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) :
    triple_coordinate_term ν r N (X * q) ≤ r * triple_coordinate_term ν r N q := by
  cases N with
  | zero => rw [truncated_norm_zero_of_x_mul]; exact mul_nonneg hr (triple_coordinate_term_nonneg ν hr _ _)
  | succ N =>
    rw [triple_coordinate_succ_mul_variable]
    exact mul_le_mul_of_nonneg_left (truncated_norm_mono ν hr (by omega) q) hr

theorem truncated_norm_x_pow_mul_le (hr : 0 ≤ r) (N j : ℕ) (q : PowerSeries R) :
    triple_coordinate_term ν r N (X ^ j * q) ≤ r ^ j * triple_coordinate_term ν r N q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (truncated_norm_x_mul_le ν hr N _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem truncated_norm_succ_x_pow_mul_le (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries R) :
    triple_coordinate_term ν r (N + 1) (X ^ j * q) ≤ r ^ j * triple_coordinate_term ν r N q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, triple_coordinate_succ_mul_variable, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (truncated_norm_x_pow_mul_le ν hr N i q) hr

theorem truncated_norm_mul_le_1 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    triple_coordinate_term ν r N (p * q) ≤ triple_coordinate_term ν r N p * triple_coordinate_term ν r N q := by
  unfold triple_coordinate_term
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  calc ∑ k ∈ range (N + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (N + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (seminorm_sum_le ν _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ ν (coeff i p) * ν (coeff (k - i) q) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (N + 1), ∑ k ∈ Ico i (N + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (N + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem truncated_norm_mul_le_of_const_zero (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} (hp : constantCoeff p = 0)
    (q : PowerSeries R) :
    triple_coordinate_term ν r (N + 1) (p * q) ≤ triple_coordinate_term ν r (N + 1) p * triple_coordinate_term ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  rw [mul_assoc, triple_coordinate_succ_mul_variable, triple_coordinate_succ_mul_variable, mul_assoc]
  exact mul_le_mul_of_nonneg_left (truncated_norm_mul_le_1 ν hr N p' q) hr

theorem series_bound_pow_le (hν : ν 1 ≤ 1) (hr : 0 ≤ r) (N n : ℕ) (p : PowerSeries R) :
    triple_coordinate_term ν r N (p ^ n) ≤ triple_coordinate_term ν r N p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact truncated_norm_one_le ν hν N
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (truncated_norm_mul_le_1 ν hr N _ _).trans (mul_le_mul_of_nonneg_right ih (triple_coordinate_term_nonneg ν hr N p))

theorem truncated_norm_congr {N : ℕ} {p q : PowerSeries R} (h : ∀ k ≤ N, coeff k p = coeff k q) :
    triple_coordinate_term ν r N p = triple_coordinate_term ν r N q :=
  sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private theorem truncated_norm_inverse_le_two (hν : ν 1 ≤ 1) (hr : 0 ≤ r) {W V : PowerSeries R} (hWV : W * V = 1)
    (polynomial_condition_6 : constantCoeff W = 1) (hW : ∀ N, triple_coordinate_term ν r N (W - 1) ≤ 1 / 2) (N : ℕ) :
    triple_coordinate_term ν r N V ≤ 2 := by
  have hV : V = 1 - (W - 1) * V := by rw [sub_mul, hWV, one_mul]; ring
  have h0 : constantCoeff (W - 1) = 0 := by simp [polynomial_condition_6]
  induction N with
  | zero =>
    have hc : coeff 0 V = 1 := by
      have := congrArg constantCoeff hWV
      rw [map_mul, polynomial_condition_6, one_mul, map_one] at this
      simpa using this
    simp only [triple_coordinate_term, zero_add, range_one, sum_singleton, hc, pow_zero, mul_one]
    linarith
  | succ N ih =>
    rw [hV]
    calc triple_coordinate_term ν r (N + 1) (1 - (W - 1) * V)
        ≤ triple_coordinate_term ν r (N + 1) 1 + triple_coordinate_term ν r (N + 1) ((W - 1) * V) := series_bound_sub_le ν hr _ _ _
      _ ≤ 1 + 1 / 2 * 2 := by
        refine add_le_add (truncated_norm_one_le ν hν _) ?_
        refine (truncated_norm_mul_le_of_const_zero ν hr N h0 V).trans ?_
        exact mul_le_mul (hW _) ih (triple_coordinate_term_nonneg ν hr _ _) (by norm_num)
      _ = 2 := by norm_num

theorem coeff_pow_seminorm_bounds (hν : ν 1 ≤ 1) (hr : 0 < r) {W V : PowerSeries R} (hWV : W * V = 1)
    (polynomial_condition_6 : constantCoeff W = 1) (hW : ∀ N, triple_coordinate_term ν r N (W - 1) ≤ 1 / 2) (j n : ℕ) :
    ν (coeff n (W ^ j)) ≤ 2 ^ j / r ^ n ∧ ν (coeff n (V ^ j)) ≤ 2 ^ j / r ^ n := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have key : ∀ q : PowerSeries R, triple_coordinate_term ν r n q ≤ 2 → ν (coeff n (q ^ j)) ≤ 2 ^ j / r ^ n := by
    intro q hq
    rw [le_div_iff₀ hrn]
    refine (weighted_coeff_le_truncated_norm ν hr.le le_rfl _).trans ?_
    exact (series_bound_pow_le ν hν hr.le n j q).trans
      (pow_le_pow_left₀ (triple_coordinate_term_nonneg ν hr.le n q) hq j)
  refine ⟨key W ?_, key V (truncated_norm_inverse_le_two ν hν hr.le hWV polynomial_condition_6 hW n)⟩
  calc triple_coordinate_term ν r n W = triple_coordinate_term ν r n (1 + (W - 1)) := by rw [add_sub_cancel]
    _ ≤ triple_coordinate_term ν r n 1 + triple_coordinate_term ν r n (W - 1) := triple_coordinate_term_subadditive  ν hr.le _ _ _
    _ ≤ 1 + 1 / 2 := add_le_add (truncated_norm_one_le ν hν n) (hW n)
    _ ≤ 2 := by norm_num

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PowerSeriesSeminorm

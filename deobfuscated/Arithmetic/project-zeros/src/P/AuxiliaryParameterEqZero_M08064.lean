module
public import P.AuxiliaryParametersSucc_M39936

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1

def integer_cutoff (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def error_exponent (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def indexed_error_term (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def indexed_scale (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - error_exponent γ e) * indexed_error_term e (integer_cutoff γ e) i + error_exponent γ e * indexed_error_term e (integer_cutoff γ e + 1) i

theorem fractional_parameter_bounds {γ e : ℝ} : 0 ≤ error_exponent γ e ∧ error_exponent γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem cutoff_add_remainder {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (integer_cutoff γ e : ℝ) + error_exponent γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold integer_cutoff error_exponent
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem cutoff_remainder_identity {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((integer_cutoff γ e : ℝ) + error_exponent γ e) - 2 * e := by
  have lie_bracket_eq_zero_of_ne : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [cutoff_add_remainder hγ he, mul_add, h4]
  ring

theorem indexed_scale_eq_zero {γ e : ℝ} {i : ℕ} (hi : integer_cutoff γ e ≤ i) : indexed_scale γ e i = 0 := by
  unfold indexed_scale indexed_error_term
  have hb : (integer_cutoff γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((integer_cutoff γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((integer_cutoff γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem indexed_scale_eq_weighted_squares {γ e : ℝ} {j s : ℕ} (h : integer_cutoff γ e = j + s + 1) :
    indexed_scale γ e j =
      2 * e * ((1 - error_exponent γ e) * (s : ℝ) ^ 2 + error_exponent γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold indexed_scale indexed_error_term
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem weighted_sequence_sum_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : integer_cutoff γ e = i + s + 1) :
    weighted_sequence_term γ (indexed_scale γ e) i =
      2 * e * ((1 - error_exponent γ e) * ((s : ℝ) + 1) ^ 2 + error_exponent γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := cutoff_remainder_identity hγ he
    have hb : (integer_cutoff γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show indexed_scale γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, indexed_scale_eq_weighted_squares hs]
    linear_combination hg
  · show indexed_scale γ e k = _
    rw [indexed_scale_eq_weighted_squares (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem weighted_sequence_tail_le {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : integer_cutoff γ e ≤ i) :
    weighted_sequence_term γ (indexed_scale γ e) i ≤ 2 * e * error_exponent γ e := by
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  rcases i with _ | k
  · have analytic_polynomial_condition_of_special_linear : integer_cutoff γ e = 0 := by omega
    have hg := cutoff_remainder_identity                    hγ he
    rw [analytic_polynomial_condition_of_special_linear] at hg
    push_cast at hg
    show indexed_scale γ e 0 + max γ 0 ≤        _
    rw [indexed_scale_eq_zero hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show indexed_scale γ e k ≤ _
    by_cases hk : integer_cutoff γ e ≤ k
    · rw [indexed_scale_eq_zero hk]
      exact mul_nonneg (by linarith) hy0
    · rw [indexed_scale_eq_weighted_squares (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem positive_part_sum_succ {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : integer_cutoff γ e = i + s + 1) :
    max ((weighted_sequence_term γ (indexed_scale γ e) i + indexed_scale γ e i) / 2 - e) 0 =
      2 * e * ((1 - error_exponent γ e) * ((s : ℝ) * (s + 1)) + error_exponent γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  have h_loc_11266 : 0 ≤ 1 - error_exponent γ e := by linarith
  rw [weighted_sequence_sum_sq hγ he hs, indexed_scale_eq_weighted_squares hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le h_loc_11266) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem positive_part_sum_pred {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : integer_cutoff γ e = i + s + 1) :
    max ((indexed_scale γ e i + indexed_scale γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - error_exponent γ e) * (((s : ℝ) - 1) * s) + error_exponent γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  have h_loc_11266 : 0 ≤ 1 - error_exponent γ e := by linarith
  rcases s with _ | t
  · rw [indexed_scale_eq_weighted_squares (s := 0) hs, indexed_scale_eq_zero (by omega : integer_cutoff γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [indexed_scale_eq_weighted_squares hs,
      indexed_scale_eq_weighted_squares (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le h_loc_11266) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem indexed_scale_fixed_point {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    exists_aeval_compatible_specialization γ e (indexed_scale γ e) = indexed_scale γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  show (max ((weighted_sequence_term γ (indexed_scale γ e) i + indexed_scale γ e i) / 2 - e) 0 +
      max ((indexed_scale γ e i + indexed_scale γ e (i + 1)) / 2 - e) 0) / 2 = indexed_scale γ e i
  rcases le_or_gt (integer_cutoff γ e) i with hib | hib
  · have hP := weighted_sequence_tail_le hγ he hib
    have h_loc_17223 : e * error_exponent γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [indexed_scale_eq_zero hib, indexed_scale_eq_zero (by omega : integer_cutoff γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, integer_cutoff γ e = i + s + 1 := ⟨integer_cutoff γ e - i - 1, by omega⟩
    rw [positive_part_sum_succ hγ he hs, positive_part_sum_pred he hs, indexed_scale_eq_weighted_squares hs]
    ring

theorem indexed_scale_nonneg {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ indexed_scale γ e i := by
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  have h_loc_11266 : 0 ≤ 1 - error_exponent γ e := by linarith
  unfold indexed_scale indexed_error_term
  exact add_nonneg (mul_nonneg h_loc_11266 (by positivity)) (mul_nonneg hy0 (by positivity))

theorem positive_part_sq_le_scale {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * indexed_scale γ e i := by
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  have h_loc_11266 : 0 ≤ 1 - error_exponent γ e := by linarith
  have hg := cutoff_remainder_identity hγ he
  rcases le_or_gt (integer_cutoff γ e) i with hib | hib
  · have hb : (integer_cutoff γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [indexed_scale_eq_zero hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, integer_cutoff γ e = i + s + 1 := ⟨integer_cutoff γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + error_exponent γ e) := by
      linear_combination hg
    rw [indexed_scale_eq_weighted_squares hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 h_loc_11266)]

theorem indexed_scale_le_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * indexed_scale γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := fractional_parameter_bounds (γ := γ) (e := e)
  have hg := cutoff_remainder_identity hγ he
  rcases le_or_gt (integer_cutoff γ e) i with hib | hib
  · rw [indexed_scale_eq_zero hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, integer_cutoff γ e = i + s + 1 := ⟨integer_cutoff γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + error_exponent γ e) + 2 * e := by
      linear_combination hg
    rw [indexed_scale_eq_weighted_squares hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (error_exponent γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem auxiliary_parameters_le_scale {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : exists_uniform_auxiliary_parameters γ e N ≤ indexed_scale γ e := by
  induction N with
  | zero => exact fun i => indexed_scale_nonneg he i
  | succ n ih =>
    have hs : exists_uniform_auxiliary_parameters γ e (n + 1) = exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc exists_aeval_compatible_specialization γ e (exists_uniform_auxiliary_parameters γ e n) ≤ exists_aeval_compatible_specialization γ e (indexed_scale γ e) := specialization_mono le_rfl ih
      _ = indexed_scale γ e := indexed_scale_fixed_point hγ he

theorem auxiliary_parameters_zero_of_cutoff {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : integer_cutoff γ e ≤ i) : exists_uniform_auxiliary_parameters γ e N i = 0 :=
  le_antisymm ((auxiliary_parameters_le_scale hγ he N i).trans (indexed_scale_eq_zero hi).le) (uniform_auxiliary_parameter_nonneg γ e N i)

theorem auxiliary_parameter_eq_zero {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    exists_uniform_auxiliary_parameters γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [auxiliary_parameters_eq_zero hγ he.le N]
  · exact auxiliary_parameters_zero_of_cutoff hγ.le he N (Nat.floor_le_of_le hi)

end com_125.ValuativeRankOneBounds

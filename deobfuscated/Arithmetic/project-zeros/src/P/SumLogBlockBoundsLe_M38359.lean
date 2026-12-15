module
public import P.ValuationBoundNearUnity_M34558

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1 MeasureTheory Set
open scoped ENNReal

def finite_measure_bound_3 (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def measure_bound (B : ℕ) : ℝ := 1 / (2 * B + 2)

def add_five_div_add_one (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def window_weight (B₁ B : ℕ) (μ : ℝ) : ℝ := max (add_five_div_add_one B - 4 * B * μ / finite_measure_bound_3 B₁) 0

def indexed_mass_bound (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) * exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i

def measure_threshold (B₁ : ℕ) : ℝ := 6 * Real.log (finite_measure_bound_3 B₁)

private lemma coe_finite_measure_bound (B₁ : ℕ) : (finite_measure_bound_3 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold finite_measure_bound_3; push_cast; ring

private lemma finite_measure_bound_pos (B₁ : ℕ) : (0 : ℝ) < finite_measure_bound_3 B₁ := by
  rw [coe_finite_measure_bound]; positivity

private lemma measure_bound_pos_1 (B : ℕ) : 0 < measure_bound B := by
  unfold measure_bound; positivity

private lemma finite_measure_bound_pos_3 (B : ℕ) : 0 < add_five_div_add_one B := by
  unfold add_five_div_add_one; positivity

private lemma finite_measure_bound_le_seven_thirds {B : ℕ} (hB : 2 ≤ B) : add_five_div_add_one B ≤ 7 / 3 := by
  have h_subset_119 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold add_five_div_add_one
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma prime_pair_shift_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := measure_bound_pos_1 B
    linarith

private lemma window_weight_antitone (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    window_weight B₁ B ν ≤ window_weight B₁ B μ := by
  unfold window_weight
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / finite_measure_bound_3 B₁ ≤ 4 * B * ν / finite_measure_bound_3 B₁ := by gcongr
  linarith

private lemma sum_log_block_bounds_le (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma log_increment_le_log_measure_bound (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (finite_measure_bound_3 B₁) := by
  refine (sum_log_block_bounds_le B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [coe_finite_measure_bound]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma integral_mul_shift_bound (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) *
        exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := measure_bound_pos_1 B
  have h_ne_zero_669 : 0 ≤ window_weight B₁ B μ := le_max_right _ _
  have h_loc_7053 : window_weight B₁ B μ ≤ add_five_div_add_one B := by
    unfold window_weight
    apply max_le _ (finite_measure_bound_pos_3 B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / finite_measure_bound_3 B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := finite_measure_bound_le_seven_thirds hB
  have h1 := auxiliary_parameters_le_scale h_ne_zero_669 he (valuation_bound_near_unity B) i
  have h2 := indexed_scale_le_sq h_ne_zero_669 he i
  have h_le_6342 : 0 ≤ 4 * measure_bound B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (window_weight B₁ B μ - 4 * measure_bound B * i) 0 ≤ window_weight B₁ B μ :=
    max_le (by linarith) h_ne_zero_669
  have h5 : (max (window_weight B₁ B μ - 4 * measure_bound B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have abv_100 : 8 * measure_bound B * exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * measure_bound B)
    linarith
  have exh_100 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left abv_100 exh_100

theorem indexed_mass_bound_antitone (B₁ : ℕ) (μ : ℝ) : Antitone (indexed_mass_bound B₁ μ) := by
  intro i j hij
  unfold indexed_mass_bound
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (antitone_auxiliary_index _ _ _ hij) (prime_pair_shift_nonneg B)

theorem indexed_mass_antitone (B₁ i : ℕ) : Antitone fun μ : ℝ => indexed_mass_bound B₁ μ i := by
  intro μ ν hμν
  unfold indexed_mass_bound
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (monotone_auxiliary_parameter _ _ (window_weight_antitone B₁ B hμν) i) (prime_pair_shift_nonneg B)

theorem indexed_mass_le_threshold {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    indexed_mass_bound B₁ μ i ≤ measure_threshold B₁ := by
  unfold indexed_mass_bound measure_threshold
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * measure_bound B) *
          exists_uniform_auxiliary_parameters (window_weight B₁ B μ) (measure_bound B) (valuation_bound_near_unity B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact integral_mul_shift_bound B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (finite_measure_bound_3 B₁) := by
        have := log_increment_le_log_measure_bound B₁
        linarith

theorem indexed_mass_eq_zero_of_large {B₁ : ℕ} {μ : ℝ} (hμ : (finite_measure_bound_3 B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    indexed_mass_bound B₁ μ i = 0 := by
  unfold indexed_mass_bound
  apply Finset.sum_eq_zero
  intro B hB
  have submodule_independence : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := finite_measure_bound_pos B₁
  have hγ : window_weight B₁ B μ = 0 := by
    unfold window_weight
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / finite_measure_bound_3 B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : add_five_div_add_one B ≤ 4 * (B : ℝ) / 3 := by
      unfold add_five_div_add_one
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, auxiliary_parameters_eq_zero le_rfl (measure_bound_pos_1 B).le]
  simp

theorem indexed_mass_bound_eq_zero {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (finite_measure_bound_3 B₁ : ℝ) / 8 + 2 ≤ i) : indexed_mass_bound B₁ μ i = 0 := by
  unfold indexed_mass_bound
  apply Finset.sum_eq_zero
  intro B hB
  have submodule_independence : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have h_loc_20404 : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := finite_measure_bound_pos B₁
  have he := measure_bound_pos_1 B
  have h_ne_zero_669 : 0 ≤ window_weight B₁ B μ := le_max_right _ _
  have hτ := finite_measure_bound_pos_3 B
  have h_loc_7053 : window_weight B₁ B μ < add_five_div_add_one B := by
    unfold window_weight
    have : 0 < 4 * (B : ℝ) * μ / finite_measure_bound_3 B₁ := by positivity
    exact max_lt (by linarith) hτ
  have h_le_6528 : window_weight B₁ B μ / (4 * measure_bound B) = window_weight B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold measure_bound
    field_simp
    ring
  have h_loc_4980 : add_five_div_add_one B * ((B : ℝ) + 1) = B + 5 := by
    unfold add_five_div_add_one
    field_simp
  have hx : window_weight B₁ B μ / (4 * measure_bound B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [h_le_6528]
    push_cast
    rw [coe_finite_measure_bound] at hi
    have : window_weight B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← h_loc_4980]
      exact mul_lt_mul_of_pos_right h_loc_7053 (by positivity)
    linarith
  have hfix : integer_cutoff (window_weight B₁ B μ) (measure_bound B) ≤ i := by
    unfold integer_cutoff
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [auxiliary_parameters_zero_of_cutoff h_ne_zero_669 he _ hfix]
  simp

end com_125.ValuativeRankOneBounds

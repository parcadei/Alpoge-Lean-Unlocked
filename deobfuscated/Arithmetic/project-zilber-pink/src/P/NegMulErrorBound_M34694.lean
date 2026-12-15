module

public import P.EventuallySiegelFamilyEstimate_M72616

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open MetricCone

theorem halving_induction {P : ℕ → ℝ → ℝ → Prop} {Δ Z h : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r 1 z)
    (step : ∀ r < N, ∀ α z, 30 * Δ ≤ z → z ≤ Z → 1 - r * h ≤ α → α ≤ 1 → P r α (z / 2 + Δ) →
      P (r + 1) (α - h) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r →
      ∃ α, 1 - r * h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₃ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₃)⟩
  | succ m ih =>
    intro hm z h₁ h₂ h₃
    have hr : 0 ≤ ((m + 1 : ℕ) : ℝ) * h := by positivity
    rcases le_total z (30 * Δ) with hz | hz
    · exact ⟨1, by linarith, le_rfl, base _ z h₁ hz⟩
    have hp : Δ * 1 ≤ Δ * (5 / 3) ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hΔ
    rw [pow_succ] at h₃
    obtain ⟨α, hα₁, hα₂, hP⟩ := ih (by omega) (z / 2 + Δ) (by linarith) (by linarith) (by linarith)
    refine ⟨α - h, ?_, by linarith, step m (by omega) α z hz h₂ hα₁ hα₂ hP⟩
    push_cast
    linarith

theorem scale_le_geometric_power (C₁ : ℝ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [eval_threshold_atom (3 * |C₁| + 1), eventually_scale_bounds] with s ht hp
  have blo_104 : Real.exp s.t = s.J := Real.exp_log (by linarith [hp.2.1, hp.2.2])
  have hk₀ : (⌊s.t⌋₊ : ℝ) ≤ s.t := Nat.floor_le (by linarith)
  have hk₁ : s.t < ⌊s.t⌋₊ + 1 := Nat.lt_floor_add_one _
  have he := Real.exp_one_lt_d9
  have he₂ : Real.exp 2 ≤ (5 / 3) ^ 5 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hk := Real.add_one_le_exp (⌊s.t⌋₊ : ℝ)
  calc C₁ * s.J ≤ |C₁| * (Real.exp 1 * Real.exp ⌊s.t⌋₊) := by
        rw [← Real.exp_add, ← blo_104]
        exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (abs_nonneg _)
    _ ≤ Real.exp ⌊s.t⌋₊ * Real.exp ⌊s.t⌋₊ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        nlinarith [abs_nonneg C₁]
    _ = Real.exp 2 ^ ⌊s.t⌋₊ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ ((5 / 3) ^ 5) ^ ⌊s.t⌋₊ := pow_le_pow_left₀ (Real.exp_pos _).le he₂ _
    _ ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_floor (by push_cast; linarith))

theorem ceil_pow_le_twice {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [eval_threshold_atom 5] with s ht
  have h₅ : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  have hc := Nat.le_ceil (s.t ^ κ)
  refine ⟨by exact_mod_cast h₅.trans hc, hc, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s.t ^ κ)]

def neg_mul_error_bound (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.eval_append_rename_right (κ + 5) + r * (s.eval_append_rename_right (κ + 6) + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k + s.eval_append_rename_right (κ + 5))

theorem coefficient_error_le_sqrt {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k r : ℝ, 0 < k →
    k ≤ 2 * s.t ^ κ → r ≤ 5 * s.t →
    k * (neg_mul_error_bound s κ k r + s.eval_append_rename_right (κ + 6)) ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t) := by
  filter_upwards [eval_threshold_atom (1536 ^ 2 * n), eval_threshold_atom 1, eventually_half_inv_le_sqrt_and_sqrt_le_inv] with s ht ht₁ hw
  intro k r hk hk₂ hr
  have ht₀ : 0 < s.t := by linarith
  have he : ∀ m, s.eval_append_rename_right m = s.t⁻¹ ^ m := fun _ => rfl
  have hη : 2 * s.weight_pairing_of_twisted_conjugacy = 2 * s.t⁻¹ ^ 2 := rfl
  set i := s.t⁻¹
  have hi₀ : 0 < i := inv_pos.2 ht₀
  have hti : s.t * i = 1 := mul_inv_cancel₀ ht₀.ne'
  have hi₁ : i ≤ 1 := inv_le_one_of_one_le₀ ht₁
  have hP : k * i ^ κ ≤ 2 := (mul_le_mul_of_nonneg_right hk₂ (pow_nonneg hi₀.le _)).trans_eq
    (by rw [mul_assoc, ← mul_pow, hti, one_pow, mul_one])
  have hP₀ : 0 ≤ k * i ^ κ := mul_nonneg hk.le (pow_nonneg hi₀.le _)
  have hE : k * (neg_mul_error_bound s κ k r + s.eval_append_rename_right (κ + 6)) = k * i ^ κ * i ^ 5 + r * (k * i ^ κ * i ^ 6
      + 2 * i ^ 2 * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) + k * i ^ κ * i ^ 5) + k * i ^ κ * i ^ 6 := by
    simp only [neg_mul_error_bound, he, hη]
    field_simp
    ring
  set a := √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hB : 0 ≤ k * i ^ κ * i ^ 6 + 2 * i ^ 2 * a + k * i ^ κ * i ^ 5 := by positivity
  have h₅ := mul_le_mul_of_nonneg_right hr hB
  have h₄ : i ^ 5 ≤ i ^ 4 := pow_le_pow_of_le_one hi₀.le hi₁ (by norm_num)
  have h₆ : i ^ 6 ≤ i ^ 4 := pow_le_pow_of_le_one hi₀.le hi₁ (by norm_num)
  have h_loc_3752 : k * (neg_mul_error_bound s κ k r + s.eval_append_rename_right (κ + 6)) ≤ 24 * i ^ 4 + 10 * i * a := by
    rw [hE]
    have h₁ := mul_le_mul_of_nonneg_left h₄ hP₀
    have h₂ := mul_le_mul_of_nonneg_left h₆ hP₀
    have h₃ := mul_le_mul_of_nonneg_right hP (pow_nonneg hi₀.le 4)
    linear_combination h₅ + (5 * k * i ^ κ * i ^ 5 + 10 * i * a + 5 * k * i ^ κ * i ^ 4) * hti
      + 6 * h₁ + h₂ + 12 * h₃
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hst : 0 < √s.t := Real.sqrt_pos.2 ht₀
  have wed_100 : √(n : ℝ) * √s.t ≤ s.t / 1536 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have h_loc_18471 : √(n : ℝ) * √s.t * i ≤ 1 / 1536 :=
    (mul_le_mul_of_nonneg_right wed_100 hi₀.le).trans_eq (by rw [div_mul_eq_mul_div, hti])
  have h₃ : i ^ 3 ≤ i := by nlinarith [pow_le_one₀ hi₀.le hi₁ (n := 2)]
  rw [le_div_iff₀ (by positivity)]
  calc k * (neg_mul_error_bound s κ k r + s.eval_append_rename_right (κ + 6)) * (16 * √(n : ℝ) * √s.t)
        ≤ (24 * i ^ 4 + 10 * i * a) * (16 * √(n : ℝ) * √s.t) := by gcongr
    _ = 16 * (√(n : ℝ) * √s.t * i) * (24 * i ^ 3 + 10 * a) := by ring
    _ ≤ 16 * (1 / 1536) * (24 * i ^ 3 + 10 * a) := by gcongr
    _ ≤ a := by nlinarith [hw.1]

theorem prime_measure_error_bounds (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ neg_mul_error_bound s (a + 3) k r + r * (1 / k) * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ≤ s.eval_append_rename_right a := by
  filter_upwards [eval_threshold_atom 4, eventually_half_inv_le_sqrt_and_sqrt_le_inv] with s ht hw
  intro k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have he : ∀ m, s.eval_append_rename_right m = s.t⁻¹ ^ m := fun _ => rfl
  have hη : 2 * s.weight_pairing_of_twisted_conjugacy = 2 * s.t⁻¹ ^ 2 := rfl
  set i := s.t⁻¹
  have hi₀ : 0 < i := inv_pos.2 ht₀
  have hti : s.t * i = 1 := mul_inv_cancel₀ ht₀.ne'
  have hi₄ : i ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hk₀ : 0 < k := (pow_pos ht₀ _).trans_le hk
  have hx₀ : 0 ≤ i ^ a := pow_nonneg hi₀.le _
  have hx₁ : i ^ a ≤ 1 := pow_le_one₀ hi₀.le (by linarith)
  have hq : 1 / k ≤ i ^ a * i ^ 3 := by
    rw [← pow_add, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos ht₀ _) hk
  have hq₀ : 0 ≤ 1 / k := one_div_nonneg.2 hk₀.le
  have hri : r * i ≤ 5 := by nlinarith
  have h₃ : i ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi₀.le hi₄ 3).trans_eq (by norm_num)
  have hrq : r * (1 / k) ≤ 5 * i ^ a * i ^ 2 := by
    calc r * (1 / k) ≤ r * (i ^ a * i ^ 3) := mul_le_mul_of_nonneg_left hq hr₀
      _ = r * i * (i ^ a * i ^ 2) := by ring
      _ ≤ 5 * (i ^ a * i ^ 2) := mul_le_mul_of_nonneg_right hri (by positivity)
      _ = _ := by ring
  refine ⟨by nlinarith, ?_⟩
  have hE : neg_mul_error_bound s (a + 3) k r + r * (1 / k) * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) = i ^ a * i ^ 8
      + r * i * (i ^ a * i ^ 8 + 2 * i * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) * (1 / k) + i ^ a * i ^ 7)
      + r * (1 / k) * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) := by
    simp only [neg_mul_error_bound, he, hη]
    field_simp
    ring
  set w := √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  rw [hE, he]
  have combine_arithmetic_bounds : 0 ≤ i ^ a * i ^ 8 + 2 * i * w * (1 / k) + i ^ a * i ^ 7 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hri combine_arithmetic_bounds
  have h₂ : r * (1 / k) * w ≤ 5 * i ^ a * i ^ 3 := by
    calc r * (1 / k) * w ≤ r * (1 / k) * i := mul_le_mul_of_nonneg_left hw.2 (by positivity)
      _ = r * i * (1 / k) := by ring
      _ ≤ 5 * (i ^ a * i ^ 3) := mul_le_mul hri hq hq₀ (by norm_num)
      _ = _ := by ring
  have h₄ : i * w * (1 / k) ≤ 1 * 1 * (i ^ a * i ^ 3) := by gcongr <;> linarith [hw.2]
  have h₇ : i ^ 7 ≤ i ^ 3 := pow_le_pow_of_le_one hi₀.le (by linarith) (by norm_num)
  have h₈ : i ^ 8 ≤ i ^ 3 := pow_le_pow_of_le_one hi₀.le (by linarith) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h₇ hx₀, mul_le_mul_of_nonneg_left h₈ hx₀,
    mul_le_mul_of_nonneg_left h₃ hx₀]

theorem halving_error_bound {j n z Δ q : ℝ} (degree_budget : 0 ≤ j) (hj : j + 1 ≤ n) (hΔ : 0 ≤ Δ)
    (h₁ : z / 2 - 1 ≤ q) (h₂ : q ≤ z / 2) :
    (j + 1) * (z / 2 + Δ) + j * (z - q) + q ≤ (j + 1) * z + n * (Δ + 1) := by
  nlinarith [mul_nonneg degree_budget (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 hj) hΔ]

theorem exists_residue_lift_scale (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    s.lam ^ c + s.lam ^ c' + s.finsum_over_fiber_eq_base_add_ite * (n * (s.FinitePlacePairing n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧
        s.finsum_over_fiber_eq_base_add_ite * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 3, ?_⟩
  filter_upwards [eventually_scaled_lower_bound, eventually_pairing_and_power_bounds n (by omega : 1 ≤ C₀), eval_threshold_atom 1, eventually_le_scale_parameter 3,
    aeval_bind_of_aeval_eq (3 * n * (((n : ℝ) + 4) * C₀ + 22)) 1, aeval_bind_of_aeval_eq 6 1, eventually_mul_pow_le_scale (4 * n * |C₁|) 1,
    eventually_mul_pow_le_scale 4 (c + c' + 3 + 1), eventually_le_scale 1] with s hσ hD ht h_arg_239 hln h_arg_2746 hJ₁ h_le_2898 blo_104
  simp only [pow_one] at hln h_arg_2746 hJ₁
  have hσ' : 0 ≤ s.finsum_over_fiber_eq_base_add_ite ∧ s.finsum_over_fiber_eq_base_add_ite ≤ s.lam := hσ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ten_101 : ∀ m, 3 * s.lam ^ m ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) m]
  have hmono : ∀ {a b}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have h_loc_3537 : 0 ≤ s.lam ^ (c + c' + 3) := pow_nonneg (by linarith) _
  have exists_square_parameter_configuration : ∀ r : ℝ, r ≤ 5 * s.t → (r + 1) * s.lam ^ (c + c' + 3) ≤ s.lam ^ (c + c' + 3 + 1) :=
    fun r hr => by rw [pow_succ' _ (c + c' + 3)]; exact mul_le_mul_of_nonneg_right (by linarith) h_loc_3537
  refine ⟨?_, fun j z r hj hz hzJ hr => ⟨exists_square_parameter_configuration r hr, ?_⟩⟩
  · have h_exists_127 : n * (s.FinitePlacePairing n C₀ + 1) ≤ n * ((((n : ℝ) + 4) * C₀ + 22) * s.t) := by
      gcongr; nlinarith [hD.2.1]
    have h₁ : s.finsum_over_fiber_eq_base_add_ite * (n * (s.FinitePlacePairing n C₀ + 1)) ≤ s.lam * (s.lam / 3) :=
      mul_le_mul hσ'.2 (by nlinarith) (mul_nonneg hn (by linarith [hD.1])) (by linarith)
    linarith [ten_101 c, ten_101 c', ten_101 2, hmono (by omega : c + 1 ≤ c + c' + 3),
      hmono (by omega : c' + 1 ≤ c + c' + 3), hmono (by omega : 2 + 1 ≤ c + c' + 3)]
  · have hC : 0 ≤ C₁ * s.J := hz.trans hzJ
    have h₁ : s.finsum_over_fiber_eq_base_add_ite * j * z ≤ s.J / 4 * s.J :=
      calc s.finsum_over_fiber_eq_base_add_ite * j * z = j * (s.finsum_over_fiber_eq_base_add_ite * z) := by ring
        _ ≤ n * (s.finsum_over_fiber_eq_base_add_ite * z) := mul_le_mul_of_nonneg_right hj (mul_nonneg hσ'.1 hz)
        _ ≤ n * (s.finsum_over_fiber_eq_base_add_ite * (C₁ * s.J)) := by gcongr; exact hσ'.1
        _ ≤ n * (s.lam * (C₁ * s.J)) := by gcongr; exact  hσ'.2
        _ ≤ (n * s.lam * |C₁|) * s.J := by
            nlinarith [le_abs_self C₁, mul_nonneg (mul_nonneg hn (by linarith : (0 : ℝ) ≤ s.lam))
              (by linarith : (0 : ℝ) ≤ s.J)]
        _ ≤ s.J / 4 * s.J := by gcongr; linarith
    nlinarith [exists_square_parameter_configuration r hr]

end Ari_102.PrimeLocalAnalysis.polynomial_point_condition

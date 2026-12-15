module
public import P.DerivativePermutationIff_M23106
public import P.DistLeOfApproximatesLinear_M35967

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

def Der_100.erase {g' M : ℕ} (j : Fin (g' + 1)) (a : Der_100 (g' + 1) M) : Der_100 g' M :=
  (a.1 ∘ j.succAbove, a.2 ∘ j.succAbove)

def period_bound_submatrix {g' : ℕ} (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) :
    Matrix (Fin g') (Fin g') ℂ :=
  τ.submatrix j.succAbove j.succAbove

def matrix_derivation_value {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ)
    (a : Der_100 (g' + 1) M) : ℂ :=
  if (a.1 j : ℕ) = 0 then theta_value_at_level M (period_bound_submatrix j τ) (a.erase j) else 0

private theorem quadratic_form_insert_zero {g' : ℕ} (j : Fin (g' + 1))
    (Y : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℝ) (x : Fin g' → ℝ) :
    (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) =
      x ⬝ᵥ Y.submatrix j.succAbove j.succAbove *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_succAbove _ j]

theorem period_matrix_bound_1.period_bound_submatrix {g' : ℕ} {c : ℝ} {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : period_matrix_bound_1 c τ) (j : Fin (g' + 1)) : period_matrix_bound_1 c (period_bound_submatrix j τ) := by
  obtain ⟨⟨hsym, hpos⟩, hq, hd, ho⟩ := hτ
  have is_unit_of_matrix_base_change : (w_arith.AbelianHeights_1.period_bound_submatrix j τ).map Complex.im =
      (τ.map Complex.im).submatrix j.succAbove j.succAbove := rfl
  refine ⟨⟨hsym.submatrix _, ?_⟩, fun x => ?_, fun i => hd _, fun i k => ho _ _⟩
  · rw [is_unit_of_matrix_base_change]
    exact hpos.submatrix Fin.succAbove_right_injective
  · have h := hq (Fin.insertNth j 0 x)
    rw [is_unit_of_matrix_base_change, ← quadratic_form_insert_zero]
    refine le_of_eq_of_le ?_ h
    simp [Fin.sum_univ_succAbove _ j, w_arith.AbelianHeights_1.period_bound_submatrix]

private theorem theta_characteristic_expansion {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a : Der_100 g M) :
    theta_value_at_level M τ a = ∑' n : Fin g → ℤ, theta_series_lattice_term τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) := by
  rw [theta_value_at_level, theta_value_eq_zero_shift, theta_partial_derivative, theta_multiderivative_term]
  refine tsum_congr fun n => ?_
  simp [weighted_degree_1]

private theorem theta_series_term_norm_bound {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (a : Der_100 g M) :
    Summable fun n : Fin g → ℤ => ‖theta_series_lattice_term τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M)‖ := by
  refine (summable_norm_theta_derivative 0 hτ (fun k => ((a.1 k : ℕ) : ℝ) / M)
    (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))).congr fun n => ?_
  simp [weighted_degree_1]

private theorem norm_theta_series_term_1 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖theta_series_lattice_term τ (fun k => (b k : ℂ)) u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [norm_theta_term_1]
  simp [Complex.ofReal_im]

private theorem theta_term_delete_coordinate {g' : ℕ} (j : Fin (g' + 1))
    (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) (z : Fin (g' + 1) → ℂ) {u : Fin (g' + 1) → ℝ}
    (hu : u j = 0) : theta_series_lattice_term τ z u = theta_series_lattice_term (period_bound_submatrix j τ) (z ∘ j.succAbove) (u ∘ j.succAbove) := by
  simp [theta_series_lattice_term, dotProduct, mulVec, Fin.sum_univ_succAbove _ j, hu, period_bound_submatrix]

private theorem summable_shifted_lattice_gaussian {g : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-δ * ∑ k, ((n k : ℝ) + A k) ^ 2) := by
  refine (gaussian_lattice_product_bound 0 hδ one_ne_zero 0 A).congr fun n => ?_
  have h : ∑ k, (A k + 1 * (n k : ℝ)) ^ 2 = ∑ k, ((n k : ℝ) + A k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  simp

private theorem theta_term_gaussian_bound {g M : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_1 c τ) (b u : Fin g → ℝ) (j : Fin g) (hj : 1 / (M : ℝ) ≤ |u j|) :
    ‖theta_series_lattice_term τ (fun k => (b k : ℂ)) u‖ ≤
      Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) *
        Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, u k ^ 2) := by
  rw [norm_theta_series_term_1, ← Real.exp_add, Real.exp_le_exp]
  have hY := hτ.2.1 u
  have hd := hτ.2.2.1
  have hpi := Real.pi_pos
  have h_le_5129 : 0 ≤ (τ j j).im := hc.le.trans (hd j)
  have h1 : (τ j j).im * u j ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 :=
    Finset.single_le_sum (f := fun k => (τ k k).im * u k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (hd k)) (sq_nonneg _)) (Finset.mem_univ j)
  have h2 : c * ∑ k, u k ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)
  have h3 : 1 / (M : ℝ) ^ 2 ≤ u j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hj 2
    simpa [div_pow, sq_abs] using this
  have h4 : (τ j j).im / M ^ 2 ≤ (τ j j).im * u j ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 h_le_5129
  have hpc : 0 ≤ Real.pi * c / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hY hpi.le
  have e2 := mul_le_mul_of_nonneg_left (h4.trans h1) hpc
  have spe_100 := mul_le_mul_of_nonneg_left h2 hpc
  have hrw : -(Real.pi * c / 2) * (τ j j).im / (M : ℝ) ^ 2 =
      -((Real.pi * c / 2) * ((τ j j).im / M ^ 2)) := by ring
  rw [hrw]
  nlinarith

private theorem norm_tsum_le_mul_tsum {ι : Type*} {F : ι → ℂ} {G : ι → ℝ} (hG : Summable G) (E : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ E * G n) : ‖∑' n, F n‖ ≤ E * ∑' n, G n := by
  have hs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hF (hG.mul_left E)
  calc ‖∑' n, F n‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, E * G n := hs.tsum_le_tsum hF (hG.mul_left E)
    _ = E * ∑' n, G n := tsum_mul_left

private theorem one_div_le_abs_int_add_fraction {M a : ℕ} (ha0 : a ≠ 0) (haM : a < M) (m : ℤ) :
    1 / (M : ℝ) ≤ |(m : ℝ) + (a : ℝ) / M| := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) haM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have eva_108 : (M : ℤ) * m + (a : ℤ) ≠ 0 := by
    intro h
    have hlt : (a : ℤ) < M := by exact_mod_cast haM
    have hpos : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · nlinarith
  have h1 : (1 : ℝ) ≤ |(((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs eva_108
  have h2 : (m : ℝ) + (a : ℝ) / M = (((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ) / M := by
    push_cast
    field_simp
  rw [h2, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h1 hMr.le

theorem period_difference_exp_bound (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ τ, period_matrix_bound_1 c τ → ∀ (j : Fin (g' + 1))
      (a : Der_100 (g' + 1) M),
        ‖theta_value_at_level M τ a - matrix_derivation_value M j τ a‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  classical
  refine ⟨Real.pi * c / 2, by positivity, fun M hM => ?_⟩
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Der_100 (g' + 1) M → ℝ := fun a => ∑' n : Fin (g' + 1) → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2) with h_loc_17124
  refine ⟨∑ a, S a, fun τ hτ j a => ?_⟩
  set E := Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) with hE
  have hG := summable_shifted_lattice_gaussian hδ fun k => ((a.1 k : ℕ) : ℝ) / M
  have hS : S a ≤ ∑ a, S a :=
    Finset.single_le_sum (f := S) (fun a _ => tsum_nonneg fun n => (Real.exp_pos _).le) (Finset.mem_univ a)
  have hfin : ∀ F : (Fin (g' + 1) → ℤ) → ℂ, (∀ n, ‖F n‖ ≤ E *
      Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2)) →
      ‖∑' n, F n‖ ≤ (∑ a, S a) * E := fun F hF =>
    (norm_tsum_le_mul_tsum hG E hF).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le)
  have hf := theta_series_term_norm_bound hτ.1 a
  rw [theta_characteristic_expansion]
  by_cases ha : (a.1 j : ℕ) = 0
  ·
    set f : (Fin (g' + 1) → ℤ) → ℂ := fun n => theta_series_lattice_term τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) with h_arg_5757
    have exists_weighted_homogeneous_monic_relation : matrix_derivation_value M j τ a = ∑' n, if n j = 0 then f n else 0 := by
      simp only [matrix_derivation_value, ha, ↓reduceIte]
      rw [theta_characteristic_expansion]
      have hinj : Function.Injective fun m : Fin g' → ℤ => (Fin.insertNth j 0 m : Fin (g' + 1) → ℤ) := by
        intro m m' h
        funext i
        simpa using congrFun h (j.succAbove i)
      rw [← hinj.tsum_eq]
      · refine tsum_congr fun m => ?_
        simp only [Fin.insertNth_apply_same, ↓reduceIte, h_arg_5757]
        rw [theta_term_delete_coordinate j τ _ (by simp [ha])]
        congr 1
        funext i
        simp [Der_100.erase]
      · intro n hn
        have h0 : n j = 0 := by
          by_contra h
          exact hn (by simp [h])
        refine ⟨Fin.removeNth j n, ?_⟩
        simp only [Fin.insertNth_removeNth, ← h0, Function.update_eq_self]
    have hs1 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then f n else 0 :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [h_arg_5757])
    have det_eq_weight_two_minor : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then 0 else f n :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [h_arg_5757])
    have hsplit : ∑' n, f n = (∑' n, if n j = 0 then f n else 0) + ∑' n, if n j = 0 then 0 else f n := by
      rw [← hs1.tsum_add det_eq_weight_two_minor]
      exact tsum_congr fun n => by split_ifs <;> simp
    rw [exists_weighted_homogeneous_monic_relation, hsplit, add_sub_cancel_left]
    refine hfin _ fun n => ?_
    split_ifs with hn
    · simp only [norm_zero]
      positivity
    · refine theta_term_gaussian_bound hc hτ _ _ j ?_
      have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : 1 / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hM)
      simpa [ha] using h2.trans h1
  ·
    simp only [matrix_derivation_value, ha, ↓reduceIte, sub_zero]
    exact hfin _ fun n => theta_term_gaussian_bound hc hτ _ _ j
      (one_div_le_abs_int_add_fraction ha (a.1 j).isLt (n j))

theorem exists_theta_value_norm_ge_half {g M : ℕ} {c : ℝ} (hM : 2 ≤ M) (hA : uniform_parameter_and_period_bounds g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ∃ a : Der_100 g M, 1 / 2 ≤ ‖theta_value_at_level M τ a‖ := by
  intro τ hτ
  have hδ : 1 / (matrix_size_bound_5 g : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ matrix_size_bound_5 g := by exact_mod_cast two_le_matrix_size_bound g
    rw [div_le_one (by linarith)]
    linarith
  have h_loc_15807 : uniform_parameter_bound g c 1 M := (hA g le_rfl).1.mono hδ
  have first_period_eq : 0 < M := by omega
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨l, hl, hL⟩ := theta_eq_linear_combination first_period_eq (0 : Fin g → ℤ)
  have hd := h_loc_15807 τ hτ 0 (by simp) 0 (by simp)
  have hθ : (weighted_degree_1 0 fun j => ((0 : Fin g → ℤ) j : ℝ) / M) *
      theta_series_lattice_term τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [weighted_degree_1, theta_series_lattice_term]
  have h_loc_10794 : theta_series_lattice_term τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [theta_series_lattice_term]
  rw [hθ, h_loc_10794, norm_one, mul_one, hL 0 τ hτ.1 0] at hd
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have hsum : ‖∑ a, l a * theta_partial_derivative 0 M τ 0 a‖ ≤ 1 / 2 := by
    calc ‖∑ a, l a * theta_partial_derivative 0 M τ 0 a‖ ≤ ∑ a, ‖l a‖ * ‖theta_partial_derivative 0 M τ 0 a‖ :=
          (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ a, ‖l a‖ * (1 / 2) := Finset.sum_le_sum fun a _ => by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← theta_value_eq_zero_shift]
          exact (hneg a).le
      _ = (∑ a, ‖l a‖) * (1 / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / 2) := by gcongr
      _ = 1 / 2 := one_mul _
  have h_loc_18716 : 1 / (M : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_loc_16003 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * theta_partial_derivative 0 M τ 0 a)
  rw [norm_sub_rev, norm_one] at h_loc_16003
  linarith

theorem gaussian_decay_of_period_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
      ∃ a : Der_100 g M, 1 / 2 ≤ ‖theta_value_at_level M τ a‖ := by
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hc
  exact ⟨max M₀ 2, fun M hM =>
    exists_theta_value_norm_ge_half ((le_max_right M₀ 2).trans hM) (h_loc_3537 M ((le_max_left M₀ 2).trans hM))⟩

end w_arith.AbelianHeights_1

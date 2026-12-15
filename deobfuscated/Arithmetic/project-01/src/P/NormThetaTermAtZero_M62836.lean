module
public import P.SummableNormThetaDerivative_M50379
public import P.DistLeOfApproximatesLinear_M35967
public import P.GaussianLatticeSumBound_M13575

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem dot_product_mul_vec_eq_double_sum (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * x i * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem norm_theta_term_at_zero (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    ‖theta_series_lattice_term τ 0 u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [norm_theta_term_1]
  congr 1
  simp [dotProduct]

private theorem abs_int_cast_le_sq_2 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  nlinarith [sq_abs (n : ℝ), mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr h1)]

private theorem one_le_sum_int_sq {k : Fin g → ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hi' : k i ≠ 0 := by simpa using hi
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 :=
    (abs_int_cast_le_sq_2 (k i)).trans' (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi')
  exact h1.trans (Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

private theorem norm_weighted_degree_le (s : Multiset (Fin g)) (hs : s.card ≤ 2) (u : Fin g → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hu : ∀ j, |u j| ≤ B) : ‖weighted_degree_1 s u‖ ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h | h | h
  · rw [Multiset.card_eq_zero] at h
    subst h
    simp only [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, norm_one]
    nlinarith
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h
    simp only [weighted_degree_1, Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [hu a]
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h
    simp only [weighted_degree_1, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [sq]
    exact mul_le_mul (hu a) (hu b) (abs_nonneg _) hB0

private theorem theta_quadratic_lower_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_1 c τ) {M : ℝ} (hM : 4 * g ≤ c ^ 2 * M ^ 2) {w : Fin g → ℝ} (hw : ∀ j, |M * w j| ≤ 1)
    (k : Fin g → ℤ) :
    w ⬝ᵥ τ.map Complex.im *ᵥ w + c ^ 2 * M ^ 2 / 2 * ∑ j, (k j : ℝ) ^ 2 ≤
      (fun j => w j + M * k j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => w j + M * k j := by
  obtain ⟨⟨hsym, -⟩, hei_109, hdiag, hoff⟩ := hτ
  set Y := τ.map Complex.im with hY
  have h_mem_1290 : ∀ i j, Y i j = Y j i := fun i j => by simp [hY, hsym.apply i j]
  have h_loc_8203 : ∀ i j, c * |Y i j| ≤ Y j j := fun i j => by
    rw [h_mem_1290 i j]
    simpa [hY] using hoff j i
  have h_le_5130 : ∀ j, c ≤ Y j j := fun j => by simpa [hY] using hdiag j
  have h_loc_6230 : c * ∑ j, Y j j * (k j : ℝ) ^ 2 ≤ (fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ) := hei_109 _
  rw [dot_product_mul_vec_eq_double_sum] at h_loc_6230
  rw [dot_product_mul_vec_eq_double_sum, dot_product_mul_vec_eq_double_sum]
  set D := ∑ j, Y j j * (k j : ℝ) ^ 2 with hD
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ i, ∑ j, Y i j * (w i + M * k i) * (w j + M * k j) =
      ∑ i, ∑ j, Y i j * w i * w j + M ^ 2 * ∑ i, ∑ j, Y i j * (k i : ℝ) * k j +
        ∑ i, ∑ j, Y i j * (M * w i * k j + k i * (M * w j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h_loc_5629 : ∀ i j, -(Y j j * (k j : ℝ) ^ 2 + Y i i * (k i : ℝ) ^ 2) ≤
      c * (Y i j * (M * w i * k j + k i * (M * w j))) := fun i j => by
    have h1 : |c * (Y i j * (M * w i) * k j)| ≤ Y j j * (k j : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc]
      calc c * (|Y i j| * |M * w i| * |(k j : ℝ)|) ≤ c * (|Y i j| * 1 * |(k j : ℝ)|) := by
            gcongr
            exact hw i
        _ = (c * |Y i j|) * |(k j : ℝ)| := by ring
        _ ≤ Y j j * (k j : ℝ) ^ 2 :=
            mul_le_mul (h_loc_8203 i j) (abs_int_cast_le_sq_2 _) (abs_nonneg _) (hc.le.trans (h_le_5130 j))
    have h2 : |c * (Y i j * k i * (M * w j))| ≤ Y i i * (k i : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc]
      calc c * (|Y i j| * |(k i : ℝ)| * |M * w j|) ≤ c * (|Y i j| * |(k i : ℝ)| * 1) := by
            gcongr
            exact hw j
        _ = (c * |Y i j|) * |(k i : ℝ)| := by ring
        _ ≤ Y i i * (k i : ℝ) ^ 2 :=
            mul_le_mul (hoff i j) (abs_int_cast_le_sq_2 _) (abs_nonneg _) (hc.le.trans (h_le_5130 i))
    have e : c * (Y i j * (M * w i * k j + k i * (M * w j))) =
        c * (Y i j * (M * w i) * k j) + c * (Y i j * k i * (M * w j)) := by ring
    rw [e]
    linarith [neg_abs_le (c * (Y i j * (M * w i) * k j)), neg_abs_le (c * (Y i j * k i * (M * w j)))]
  have h_loc_4251 : -(2 * g * D) ≤ c * ∑ i, ∑ j, Y i j * (M * w i * k j + k i * (M * w j)) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_loc_5629 i j
    have hl : ∑ i : Fin g, ∑ j : Fin g, -(Y j j * (k j : ℝ) ^ 2 + Y i i * (k i : ℝ) ^ 2) =
        -(2 * g * D) := by
      simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, Finset.mul_sum]
      simp only [← Finset.mul_sum]
      ring
    rw [hl] at hsum
    simpa only [Finset.mul_sum] using hsum
  have h_loc_10070 : c * ∑ j, (k j : ℝ) ^ 2 ≤ D := by
    rw [hD, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h_le_5130 j) (sq_nonneg _)
  have hD0 : 0 ≤ D := (mul_nonneg hc.le (Finset.sum_nonneg fun j _ => sq_nonneg _)).trans h_loc_10070
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have key : c * (c ^ 2 * M ^ 2 / 2 * ∑ j, (k j : ℝ) ^ 2) ≤
      c * (M ^ 2 * ∑ i, ∑ j, Y i j * (k i : ℝ) * k j +
        ∑ i, ∑ j, Y i j * (M * w i * k j + k i * (M * w j))) := by
    have hg : 0 ≤ c ^ 2 * M ^ 2 / 2 - 2 * g := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h_loc_6230 (by positivity : (0 : ℝ) ≤ c * M ^ 2), mul_nonneg hD0 hg,
      mul_le_mul_of_nonneg_right h_loc_10070 (by positivity : (0 : ℝ) ≤ c ^ 2 * M ^ 2 / 2)]
  have := le_of_mul_le_mul_left key hc
  linarith

private theorem theta_tail_estimate {c δ A S : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hA : A = Real.pi * c ^ 2 / 2)
    (hS : S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|)) {M : ℕ}
    (hM' : 1 + 4 * g / c ^ 2 + 48 * S / (A ^ 3 * δ) ≤ (M : ℝ)) : uniform_parameter_bound g c δ M := by
  intro τ hτ v wed_100 s hs
  have h_ne_zero_861 : 0 < A := by rw [hA]; positivity
  have hT : Summable fun k : Fin g → ℤ =>
      Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) :=
    (gaussian_lattice_product_bound (g := g) 0 (half_pos h_ne_zero_861) one_ne_zero 2 0).congr fun k => by simp
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun k => (Real.exp_pos _).le
  have h1 : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h2 : 0 ≤ 48 * S / (A ^ 3 * δ) := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have first_period_eq : (0 : ℝ) < M := by linarith
  have h_loc_10984 : (M : ℝ) ≤ M ^ 2 := by nlinarith
  have hg : 4 * (g : ℝ) ≤ c ^ 2 * M ^ 2 := by
    have h : 4 * (g : ℝ) / c ^ 2 ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have h_le_8066 : 48 * S ≤ A ^ 3 * δ * M ^ 2 := by
    have h : 48 * S / (A ^ 3 * δ) ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  set w : Fin g → ℝ := fun j => (v j : ℝ) / M with hw
  have h_mem_1975 : ∀ j, |(M : ℝ) * w j| ≤ 1 := fun j => by
    simp only [hw]
    rw [mul_div_cancel₀ _ first_period_eq.ne']
    exact_mod_cast wed_100 j
  have hw1 : ∀ j, |w j| ≤ 1 := fun j => by
    have h := h_mem_1975 j
    rw [abs_mul, abs_of_pos first_period_eq] at h
    nlinarith [abs_nonneg (w j)]
  have hsplit := (theta_term_coset_expansion s (by exact_mod_cast first_period_eq) hτ.1 w 0).of_norm.tsum_eq_add_tsum_ite 0
  have h0 : (weighted_degree_1 s (fun j => w j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) *
      theta_series_lattice_term τ 0 fun j => w j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) =
      weighted_degree_1 s w * theta_series_lattice_term τ 0 w := by simp
  rw [show theta_derivative_term_1 s M τ w 0 = _ from hsplit, h0, add_sub_cancel_left]
  have hbound : ∀ k : Fin g → ℤ,
      ‖if k = 0 then 0 else weighted_degree_1 s (fun j => w j + (M : ℝ) * k j) *
          theta_series_lattice_term τ 0 fun j => w j + (M : ℝ) * k j‖ ≤
        ‖theta_series_lattice_term τ 0 w‖ * M ^ 2 * Real.exp (-(A * M ^ 2 / 2)) *
          Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) := by
    intro k
    split_ifs with hk
    · rw [norm_zero]
      positivity
    have val_151 := one_le_sum_int_sq hk
    have ha0 : 0 ≤ ∑ j, |(k j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB : ∀ j, |w j + M * k j| ≤ M * Real.exp (∑ j, |(k j : ℝ)|) := fun j => by
      have hkj : |(k j : ℝ)| ≤ ∑ j, |(k j : ℝ)| :=
        Finset.single_le_sum (f := fun j => |(k j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      calc |w j + M * k j| ≤ |w j| + |(M : ℝ) * k j| := abs_add_le _ _
        _ = |w j| + M * |(k j : ℝ)| := by rw [abs_mul, abs_of_pos first_period_eq]
        _ ≤ M * (1 + ∑ j, |(k j : ℝ)|) := by
            nlinarith [hw1 j, mul_le_mul_of_nonneg_left hkj first_period_eq.le]
        _ ≤ M * Real.exp (∑ j, |(k j : ℝ)|) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (∑ j, |(k j : ℝ)|)]) first_period_eq.le
    have hB1 : 1 ≤ M * Real.exp (∑ j, |(k j : ℝ)|) := one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_exp ha0)
    have hwt := norm_weighted_degree_le s hs _ hB1 hB
    have hgr := theta_quadratic_lower_bound hc hτ hg h_mem_1975 k
    have h_loc_3150 : ‖theta_series_lattice_term τ 0 fun j => w j + M * k j‖ ≤
        ‖theta_series_lattice_term τ 0 w‖ * Real.exp (-(A * M ^ 2 * ∑ j, (k j : ℝ) ^ 2)) := by
      rw [norm_theta_term_at_zero, norm_theta_term_at_zero, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hA]
      nlinarith [mul_le_mul_of_nonneg_left hgr Real.pi_pos.le]
    calc ‖weighted_degree_1 s (fun j => w j + (M : ℝ) * k j) * theta_series_lattice_term τ 0 fun j => w j + (M : ℝ) * k j‖
        = ‖weighted_degree_1 s (fun j => w j + (M : ℝ) * k j)‖ * ‖theta_series_lattice_term τ 0 fun j => w j + (M : ℝ) * k j‖ :=
          norm_mul _ _
      _ ≤ (M * Real.exp (∑ j, |(k j : ℝ)|)) ^ 2 *
          (‖theta_series_lattice_term τ 0 w‖ * Real.exp (-(A * M ^ 2 * ∑ j, (k j : ℝ) ^ 2))) :=
          mul_le_mul hwt h_loc_3150 (norm_nonneg _) (by positivity)
      _ = ‖theta_series_lattice_term τ 0 w‖ * M ^ 2 *
          Real.exp (2 * ∑ j, |(k j : ℝ)| + -(A * M ^ 2 * ∑ j, (k j : ℝ) ^ 2)) := by
          rw [Real.exp_add, two_mul, Real.exp_add]
          ring
      _ ≤ ‖theta_series_lattice_term τ 0 w‖ * M ^ 2 *
          Real.exp (-(A * M ^ 2 / 2) + (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [mul_nonneg h_ne_zero_861.le (mul_nonneg (sq_nonneg (M : ℝ)) (sub_nonneg.mpr val_151)),
            mul_nonneg h_ne_zero_861.le (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ j, (k j : ℝ) ^ 2)
              (by nlinarith : (0 : ℝ) ≤ M ^ 2 - 1))]
      _ = _ := by
          rw [Real.exp_add]
          ring
  have h_loc_16756 := hT.mul_left (‖theta_series_lattice_term τ 0 w‖ * M ^ 2 * Real.exp (-(A * M ^ 2 / 2)))
  have hsn := h_loc_16756.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum hbound hsn h_loc_16756).trans ?_)
  rw [tsum_mul_left, ← hS]
  have hx : 0 ≤ A * M ^ 2 / 2 := by positivity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (A * M ^ 2 / 2) ^ 3 ≤ 6 * Real.exp (A * M ^ 2 / 2) := by
    have h := Real.pow_div_factorial_le_exp _ hx 3
    norm_num [Nat.factorial] at h
    linarith
  have he : Real.exp (A * M ^ 2 / 2) * Real.exp (-(A * M ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have abv_100 : (A * M ^ 2 / 2) ^ 3 * Real.exp (-(A * M ^ 2 / 2)) ≤ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right parabolic_lie_automorphism_exp_of_nilpotent_ad (Real.exp_pos (-(A * M ^ 2 / 2))).le]
  have key : M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S ≤ δ := by
    have h : A ^ 3 * M ^ 2 * (M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S) ≤ A ^ 3 * M ^ 2 * δ :=
      calc A ^ 3 * M ^ 2 * (M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S)
          = 8 * ((A * M ^ 2 / 2) ^ 3 * Real.exp (-(A * M ^ 2 / 2))) * S := by ring
        _ ≤ 8 * 6 * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left abv_100 (by norm_num)) hS0
        _ ≤ A ^ 3 * M ^ 2 * δ := by linarith
    exact le_of_mul_le_mul_left h (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖theta_series_lattice_term τ 0 w‖ * M ^ 2 * Real.exp (-(A * M ^ 2 / 2)) * S * M ^ 2
      = ‖theta_series_lattice_term τ 0 w‖ * (M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S) := by ring
    _ ≤ ‖theta_series_lattice_term τ 0 w‖ * δ := mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = δ * ‖theta_series_lattice_term τ 0 w‖ := mul_comm _ _


theorem matrix_multiset_norm_bound (g : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
      ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
        ‖theta_derivative_term_1 s M τ (fun j => (v j : ℝ) / M) 0 -
            weighted_degree_1 s (fun j => (v j : ℝ) / M) * theta_series_lattice_term τ 0 fun j => (v j : ℝ) / M‖ ≤
          δ / M ^ 2 * ‖theta_series_lattice_term τ 0 fun j => (v j : ℝ) / M‖ := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.pi * c ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) := ⟨_, rfl⟩
  exact ⟨⌈1 + 4 * g / c ^ 2 + 48 * S / (A ^ 3 * δ)⌉₊, fun M hM =>
    theta_tail_estimate hc hδ hA hS ((Nat.le_ceil _).trans (by exact_mod_cast hM))⟩

theorem exists_theta_term_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), period_matrix_bound_1 c τ →
      ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) →
        Real.exp (-K * period_matrix_bound τ / M ^ 2) ≤ ‖theta_series_lattice_term τ 0 fun j => (v j : ℝ) / M‖ := by
  refine ⟨Real.pi * g / c, by positivity, fun M τ hτ v wed_100 => ?_⟩
  obtain ⟨-, -, -, hoff⟩ := hτ
  rw [norm_theta_term_at_zero, dot_product_mul_vec_eq_double_sum]
  apply Real.exp_le_exp.mpr
  have hu : ∀ i j, |(v i : ℝ) / M * ((v j : ℝ) / M)| ≤ 1 / M ^ 2 := fun i j => by
    have h_loc_18471 : |(v i : ℝ)| ≤ 1 := by exact_mod_cast wed_100 i
    have h_loc_9170 : |(v j : ℝ)| ≤ 1 := by exact_mod_cast wed_100 j
    rw [abs_mul, abs_div, abs_div, Nat.abs_cast]
    calc |(v i : ℝ)| / M * (|(v j : ℝ)| / M) ≤ 1 / M * (1 / M) := by gcongr
      _ = 1 / M ^ 2 := by ring
  have h_loc_5629 : ∀ i j, (τ.map Complex.im) i j * ((v i : ℝ) / M) * ((v j : ℝ) / M) ≤ (τ i i).im / c / M ^ 2 :=
    fun i j => by
      have h1 : |(τ i j).im| ≤ (τ i i).im / c := by
        rw [le_div_iff₀ hc]
        linarith [hoff i j]
      calc (τ.map Complex.im) i j * ((v i : ℝ) / M) * ((v j : ℝ) / M)
          ≤ |(τ i j).im * ((v i : ℝ) / M * ((v j : ℝ) / M))| := by
            rw [Matrix.map_apply, ← mul_assoc]
            exact le_abs_self _
        _ = |(τ i j).im| * |(v i : ℝ) / M * ((v j : ℝ) / M)| := abs_mul _ _
        _ ≤ (τ i i).im / c * (1 / M ^ 2) :=
            mul_le_mul h1 (hu i j) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = (τ i i).im / c / M ^ 2 := by ring
  have hsum : ∑ i, ∑ j, (τ.map Complex.im) i j * ((v i : ℝ) / M) * ((v j : ℝ) / M) ≤
      g / c * period_matrix_bound τ / M ^ 2 := by
    calc _ ≤ ∑ i : Fin g, ∑ j : Fin g, (τ i i).im / c / M ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_loc_5629 i j
      _ = g / c * period_matrix_bound τ / M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, period_matrix_bound,
            Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
  have h := mul_le_mul_of_nonneg_left hsum Real.pi_pos.le
  have e1 : -(Real.pi * g / c) * period_matrix_bound τ / M ^ 2 = -(Real.pi * (g / c * period_matrix_bound τ / M ^ 2)) := by ring
  rw [e1]
  linarith

private theorem norm_theta_series_term_1 (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖theta_series_lattice_term τ (fun j => (b j : ℂ)) u‖ = ‖theta_series_lattice_term τ 0 u‖ := by
  rw [norm_theta_term_1, norm_theta_term_1]
  simp

private theorem matrix_bound_of_scale_estimates {c A S : ℝ} (hc : 0 < c) (hA : A = Real.pi * c ^ 2 / 2)
    (hS : S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2)) {M : ℕ}
    (hM' : 1 + 4 * g / c ^ 2 + 4 * S / A ≤ (M : ℝ)) : period_size_condition g c M := by
  intro τ hτ u b hu
  have h_ne_zero_861 : 0 < A := by rw [hA]; positivity
  have hT : Summable fun k : Fin g → ℤ => Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) :=
    (gaussian_lattice_product_bound (g := g) 0 (half_pos h_ne_zero_861) one_ne_zero 0 0).congr fun k => by simp
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun k => (Real.exp_pos _).le
  have h1 : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h2 : 0 ≤ 4 * S / A := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have first_period_eq : (0 : ℝ) < M := by linarith
  have h_loc_10984 : (M : ℝ) ≤ M ^ 2 := by nlinarith
  have hg : 4 * (g : ℝ) ≤ c ^ 2 * M ^ 2 := by
    have h : 4 * (g : ℝ) / c ^ 2 ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hSM : 2 * S ≤ A * M ^ 2 / 2 := by
    have h : 4 * S / A ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ h_ne_zero_861] at h
    linarith
  set z : Fin g → ℂ := fun j => (b j : ℂ) with hz
  have hsplit := (theta_term_coset_expansion 0 (by exact_mod_cast first_period_eq) hτ.1 u z).of_norm.tsum_eq_add_tsum_ite 0
  have h0 : (weighted_degree_1 0 (fun j => u j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) *
      theta_series_lattice_term τ z fun j => u j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) = theta_series_lattice_term τ z u := by
    simp [weighted_degree_1]
  rw [show theta_derivative_term_1 0 M τ u z = _ from hsplit, h0]
  have hbound : ∀ k : Fin g → ℤ,
      ‖if k = 0 then 0 else weighted_degree_1 0 (fun j => u j + (M : ℝ) * k j) *
          theta_series_lattice_term τ z fun j => u j + (M : ℝ) * k j‖ ≤
        ‖theta_series_lattice_term τ 0 u‖ * Real.exp (-(A * M ^ 2 / 2)) * Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) := by
    intro k
    split_ifs with hk
    · rw [norm_zero]
      positivity
    have val_151 := one_le_sum_int_sq hk
    have hgr := theta_quadratic_lower_bound hc hτ hg hu k
    rw [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, one_mul, hz, norm_theta_series_term_1,
      norm_theta_term_at_zero, norm_theta_term_at_zero, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hK : 0 ≤ ∑ j, (k j : ℝ) ^ 2 := by linarith
    rw [hA]
    nlinarith [mul_le_mul_of_nonneg_left hgr Real.pi_pos.le,
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg c)) (mul_nonneg (sq_nonneg (M : ℝ)) (sub_nonneg.mpr val_151)),
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg c)) (mul_nonneg hK (by nlinarith : (0 : ℝ) ≤ M ^ 2 - 1))]
  have h_loc_16756 := hT.mul_left (‖theta_series_lattice_term τ 0 u‖ * Real.exp (-(A * M ^ 2 / 2)))
  have hsn := h_loc_16756.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have h_mem_588 := (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hbound hsn h_loc_16756)
  rw [tsum_mul_left, ← hS] at h_mem_588
  have hx : 2 * S ≤ Real.exp (A * M ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (A * M ^ 2 / 2)]
  have he : Real.exp (A * M ^ 2 / 2) * Real.exp (-(A * M ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h_loc_18716 : Real.exp (-(A * M ^ 2 / 2)) * S ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(A * M ^ 2 / 2))).le]
  have hr : ‖∑' k : Fin g → ℤ, if k = 0 then 0 else weighted_degree_1 0 (fun j => u j + (M : ℝ) * k j) *
      theta_series_lattice_term τ z fun j => u j + (M : ℝ) * k j‖ ≤ ‖theta_series_lattice_term τ 0 u‖ / 2 := by
    refine h_mem_588.trans ?_
    have := mul_le_mul_of_nonneg_left h_loc_18716 (norm_nonneg (theta_series_lattice_term τ 0 u))
    linarith
  have h_loc_16003 := norm_sub_le (theta_series_lattice_term τ z u + ∑' k : Fin g → ℤ, if k = 0 then 0 else
    weighted_degree_1 0 (fun j => u j + (M : ℝ) * k j) * theta_series_lattice_term τ z fun j => u j + (M : ℝ) * k j)
    (∑' k : Fin g → ℤ, if k = 0 then 0 else
      weighted_degree_1 0 (fun j => u j + (M : ℝ) * k j) * theta_series_lattice_term τ z fun j => u j + (M : ℝ) * k j)
  have hzu : ‖theta_series_lattice_term τ z u‖ = ‖theta_series_lattice_term τ 0 u‖ := by
    rw [hz]
    exact norm_theta_series_term_1 τ b u
  rw [add_sub_cancel_right, hzu] at h_loc_16003
  linarith


theorem matrix_estimate_of_degree_bound {D e M : ℕ} (hD : 0 < D) (he : 0 < e)
    (hM : 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * e ≤ M) :
    uniform_parameter_bound g (1 / D) (1 / e) M := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.pi * (1 / (D : ℝ)) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) := ⟨_, rfl⟩
  have hDA : 1 ≤ (D : ℝ) ^ 2 * A := by
    rw [hA, div_pow, one_pow]
    field_simp
    linarith [Real.pi_gt_three]
  have h_le_7875 : S ≤ (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by
    rw [hS]
    refine w_arith.AnalyticHypotheses.gaussian_lattice_sum_bound g D hD ?_
    rw [hA, div_pow, one_pow]
    field_simp
    linarith [Real.pi_gt_three]
  have h_ne_zero_861 : 0 < A := by rw [hA]; positivity
  refine theta_tail_estimate (by positivity) (by positivity) hA hS ?_
  have hMr : (1 + 4 * g * D ^ 2 + 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 6 * e : ℝ) ≤ M := by
    exact_mod_cast hM
  have h_mem_12 : 4 * (g : ℝ) / (1 / (D : ℝ)) ^ 2 = 4 * g * D ^ 2 := by
    field_simp
  have h3 : (1 : ℝ) ≤ ((D : ℝ) ^ 2 * A) ^ 3 := one_le_pow₀ hDA
  have h_loc_22387 : 48 * S / (A ^ 3 * (1 / (e : ℝ))) ≤ 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 6 * e := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 6 * e * (A ^ 3 * (1 / (e : ℝ))) =
        48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * ((D : ℝ) ^ 2 * A) ^ 3 := by
      field_simp
    rw [e1]
    have h_loc_11285 : (0 : ℝ) ≤ 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h_loc_11285]
  rw [h_mem_12]
  linarith

theorem matrix_bound_of_explicit_estimate {D M : ℕ} (hD : 0 < D)
    (hM : 1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2 ≤ M) :
    period_size_condition g (1 / D) M := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.pi * (1 / (D : ℝ)) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) := ⟨_, rfl⟩
  have h_ne_zero_861 : 0 < A := by rw [hA]; positivity
  have hDA : 1 ≤ (D : ℝ) ^ 2 * A := by
    rw [hA, div_pow, one_pow]
    field_simp
    linarith [Real.pi_gt_three]
  have hT : Summable fun k : Fin g → ℤ => Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) :=
    (gaussian_lattice_product_bound (g := g) 0 (half_pos h_ne_zero_861) one_ne_zero 0 0).congr fun k => by simp
  have hT' : Summable fun k : Fin g → ℤ =>
      Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) :=
    (gaussian_lattice_product_bound (g := g) 0 (half_pos h_ne_zero_861) one_ne_zero 2 0).congr fun k => by simp
  have h_le_7875 : S ≤ (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by
    rw [hS]
    refine (Summable.tsum_le_tsum (fun k => Real.exp_le_exp.mpr ?_) hT hT').trans
      (w_arith.AnalyticHypotheses.gaussian_lattice_sum_bound g D hD ?_)
    · have : 0 ≤ ∑ j, |(k j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · rw [hA, div_pow, one_pow]
      field_simp
      linarith [Real.pi_gt_three]
  refine matrix_bound_of_scale_estimates (by positivity) hA hS ?_
  have hMr : (1 + 4 * g * D ^ 2 + 4 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 2 : ℝ) ≤ M := by
    exact_mod_cast hM
  have h_mem_12 : 4 * (g : ℝ) / (1 / (D : ℝ)) ^ 2 = 4 * g * D ^ 2 := by
    field_simp
  have h_loc_22387 : 4 * S / A ≤ 4 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 2 := by
    rw [div_le_iff₀ h_ne_zero_861]
    have h_loc_11285 : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hDA h_loc_11285]
  rw [h_mem_12]
  linarith

end w_arith.AbelianHeights_1

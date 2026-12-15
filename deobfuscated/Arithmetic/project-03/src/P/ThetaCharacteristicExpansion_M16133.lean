module
public import P.PolynomialCutoff_M19553

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

private lemma summable_shifted_gaussian_int {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-(α * ((k : ℝ) + s) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound (α * |s| / Real.pi)
    (T := α / Real.pi) (by positivity) 0
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) h
  simp only [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : -Real.pi * (α / Real.pi * (k : ℝ) ^ 2 - 2 * (α * |s| / Real.pi) * |(k : ℝ)|) =
      -(α * (k : ℝ) ^ 2 - 2 * α * |s| * |(k : ℝ)|) := by field_simp
  rw [Int.cast_abs, e]
  have h1 : -(|s| * |(k : ℝ)|) ≤ s * k := by
    rw [← abs_mul]; exact neg_abs_le _ |>.trans (le_of_eq (by ring))
  nlinarith [sq_nonneg s]

private lemma summable_shifted_lattice_gaussian {α : ℝ} (hα : 0 < α) :
    ∀ (g : ℕ) (s : Fin g → ℝ),
      Summable fun n : Fin g → ℤ => Real.exp (-(α * ∑ i, ((n i : ℝ) + s i) ^ 2))
  | 0, _ => Summable.of_finite
  | g + 1, s => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have h := (summable_shifted_gaussian_int hα (s 0)).mul_of_nonneg
      (summable_shifted_lattice_gaussian hα g (fun i => s i.succ)) (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, ← Real.exp_add]
    ring_nf

private lemma im_real_quadratic_form_1 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma norm_theta_exponential {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℝ) :
    ‖cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) +
      2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)))‖ =
      Real.exp (-(Real.pi * (x ⬝ᵥ τ.map Complex.im *ᵥ x))) := by
  rw [Complex.norm_exp]
  congr 1
  have hy : ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) = ((x ⬝ᵥ y : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hy, Complex.add_re, ← im_real_quadratic_form_1]
  simp [Complex.mul_re, Complex.mul_im]


variable {g : ℕ}

private def lift_residue_vector_1 (M : ℕ) (a : Fin g → Fin M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((a j : ℕ) : ℝ) / M

private def theta_series_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (ch : Der_100 g M)
    (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * ((fun j => (lift_residue_vector_1 M ch.1 n j : ℂ)) ⬝ᵥ τ *ᵥ
      fun j => (lift_residue_vector_1 M ch.1 n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (lift_residue_vector_1 M ch.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((ch.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)))

private lemma theta_characteristic_expansion (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ch : Der_100 g M) : theta_value_at_level M τ ch = ∑' n, theta_series_term M τ ch n := by
  unfold theta_value_at_level the_102 theta_series_term lift_residue_vector_1
  congr 1
  funext n
  push_cast
  simp

private lemma norm_theta_summand (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (ch : Der_100 g M)
    (n : Fin g → ℤ) :
    ‖theta_series_term M τ ch n‖ =
      Real.exp (-(Real.pi * (lift_residue_vector_1 M ch.1 n ⬝ᵥ τ.map Complex.im *ᵥ lift_residue_vector_1 M ch.1 n))) :=
  norm_theta_exponential τ _ _

private lemma trace_add_norm_le_im_quadratic_form {c r : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_2 c τ) (x : Fin g → ℝ) (hx : ∀ i, r ≤ x i ^ 2) :
    c * r / 2 * ∑ i, (τ i i).im + c ^ 2 / 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  have h1 := hτ.2.2.1 x
  have h2 : r * ∑ i, (τ i i).im ≤ ∑ i, (τ i i).im * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (hc.trans_le (hτ.1 i)).le
    nlinarith [hx i]
  have h3 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)
  nlinarith

private lemma norm_theta_value_le_exp {M : ℕ} {c r : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : period_matrix_bound_2 c τ) (ch : Der_100 g M)
    (hr : ∀ i (k : ℤ), r ≤ ((k : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2) :
    ‖theta_value_at_level M τ ch‖ ≤ Real.exp (-(Real.pi * (c * r / 2 * ∑ i, (τ i i).im))) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2 *
        ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2)) := by
  have hG := summable_shifted_lattice_gaussian (α := Real.pi * c ^ 2 / 2) (by positivity) g
    (fun i => ((ch.1 i : ℕ) : ℝ) / M)
  set E := Real.exp (-(Real.pi * (c * r / 2 * ∑ i, (τ i i).im)))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ n, ‖theta_series_term M τ ch n‖ ≤ E * Real.exp (-(Real.pi * c ^ 2 / 2 *
      ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2)) := by
    intro n
    rw [norm_theta_summand, ← Real.exp_add, Real.exp_le_exp]
    have := trace_add_norm_le_im_quadratic_form hc hτ (lift_residue_vector_1 M ch.1 n) (fun i => hr i (n i))
    simp only [lift_residue_vector_1] at this ⊢
    nlinarith [Real.pi_pos]
  have hs : Summable fun n => ‖theta_series_term M τ ch n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) exists_ad_nilpotent_eigenvector_of_row_pairings (hG.mul_left E)
  rw [theta_characteristic_expansion]
  calc ‖∑' n, theta_series_term M τ ch n‖ ≤ ∑' n, ‖theta_series_term M τ ch n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ _ := hs.tsum_le_tsum exists_ad_nilpotent_eigenvector_of_row_pairings (hG.mul_left E)
    _ = _ := tsum_mul_left

private lemma sixteenth_le_shifted_sq {M : ℕ} (hM : 0 < M) (a : Fin M) (hq : M ∣ 4 * (a : ℕ))
    (hodd : 4 * (a : ℕ) / M % 2 = 1) (k : ℤ) : 1 / 16 ≤ ((k : ℝ) + ((a : ℕ) : ℝ) / M) ^ 2 := by
  obtain ⟨q, hq⟩ := hq
  have h_loc_3709 : 4 * (a : ℕ) / M = q := by rw [hq, Nat.mul_div_cancel_left _ hM]
  rw [h_loc_3709] at hodd
  have eva_108 : 4 * k + (q : ℤ) ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ (4 * k + q) ^ 2 := by nlinarith [Int.one_le_abs eva_108, sq_abs (4 * k + (q : ℤ))]
  have h_loc_21736 : (1 : ℝ) ≤ ((4 * k + q : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hqr : (4 * (a : ℕ) : ℝ) = M * q := by exact_mod_cast hq
  have e : (k : ℝ) + ((a : ℕ) : ℝ) / M = ((4 * k + q : ℤ) : ℝ) / 4 := by
    field_simp
    push_cast
    linarith
  rw [e]
  nlinarith

private lemma sum_cexp_eq_zero_of_not_dvd {M : ℕ} (k : ℤ) (hk : ¬ (M : ℤ) ∣ k) :
    ∑ t : Fin M, cexp (2 * Real.pi * I * k * ((t : ℕ) : ℂ) / M) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | first_period_eq
  · simp
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast first_period_eq.ne'
  set ζ := cexp (2 * Real.pi * I * k / M)
  have h_loc_5629 : ∀ t : ℕ, cexp (2 * Real.pi * I * k * (t : ℂ) / M) = ζ ^ t := by
    intro t
    rw [← Complex.exp_nat_mul]
    ring_nf
  simp_rw [h_loc_5629]
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i)]
  have hζ : ζ ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    apply hk
    refine ⟨m, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (k : ℂ) = M * m := by
      field_simp at hm
      linear_combination hm
    exact_mod_cast this
  rw [geom_sum_eq hζ]
  have h_loc_22117 : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * I * k / M) = k * (2 * Real.pi * I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  simp [h_loc_22117]

private lemma sum_theta_term_eq_zero_of_not_dvd {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) (j : Fin g) (hj : ¬ (M : ℤ) ∣ n j) :
    ∑ b : Fin g → Fin M, theta_series_term M τ ((fun _ => ⟨0, hM⟩), b) n = 0 := by
  have hx : lift_residue_vector_1 M (fun _ => (⟨0, hM⟩ : Fin M)) n = fun j => (n j : ℝ) := by
    funext j; simp [lift_residue_vector_1]
  have key : ∀ b : Fin g → Fin M, theta_series_term M τ ((fun _ => ⟨0, hM⟩), b) n =
      cexp (Real.pi * I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((n j : ℝ) : ℂ))) *
        ∏ i, cexp (2 * Real.pi * I * (n i : ℤ) * ((b i : ℕ) : ℂ) / M) := by
    intro b
    unfold theta_series_term
    rw [hx, Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i (t : Fin M) => cexp (2 * Real.pi * I * (n i : ℤ) *
    ((t : ℕ) : ℂ) / M))]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (sum_cexp_eq_zero_of_not_dvd _ hj))

private lemma gaussian_decay_of_period_bound {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (submodule_integrality : Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2)) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2)) ≤ 1 / 2)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : period_matrix_bound_2 c τ) :
    ∃ ch : Der_100 g M, 1 / 2 ≤ ‖theta_value_at_level M τ ch‖ := by
  set a0 : Fin g → Fin M := fun _ => ⟨0, hM⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hx : ∀ n : Fin g → ℤ, lift_residue_vector_1 M a0 n = fun j => (n j : ℝ) := by
    intro n; funext j; simp [lift_residue_vector_1, a0]
  set h : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))
  have hh : Summable h := by
    simpa using summable_shifted_lattice_gaussian (α := Real.pi * c ^ 2 / 4) (by positivity) g 0
  have h_le_3485 : Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by
    simpa using summable_shifted_lattice_gaussian (α := Real.pi * c ^ 2 / 2) (by positivity) g 0
  set ε := Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2))
  have h_loc_5629 : ∀ b n, ‖theta_series_term M τ (a0, b) n‖ ≤
      Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by
    intro b n
    rw [norm_theta_summand, Real.exp_le_exp]
    have := trace_add_norm_le_im_quadratic_form (r := 0) hc hτ (lift_residue_vector_1 M a0 n) (fun i => sq_nonneg _)
    simp only [hx] at this ⊢
    nlinarith [Real.pi_pos]
  have qua_113 : ∀ b, Summable (theta_series_term M τ (a0, b)) := fun b =>
    Summable.of_norm_bounded h_le_3485 (h_loc_5629 b)
  set A : (Fin g → ℤ) → ℂ := fun n => ∑ b, theta_series_term M τ (a0, b) n
  have hA : Summable A := summable_sum fun b _ => qua_113 b
  have h_loc_3284 : ∑ b, theta_value_at_level M τ (a0, b) = ∑' n, A n := by
    simp only [theta_characteristic_expansion]
    exact (Summable.tsum_finsetSum fun b _ => qua_113 b).symm
  have h_ne_zero_861 : A 0 = (M : ℂ) ^ g := by
    simp [A, theta_series_term, lift_residue_vector_1, a0, dotProduct]
  have htail : ∀ n, ‖if n = 0 then 0 else A n‖ ≤ (M : ℝ) ^ g * (ε * h n) := by
    intro n
    split_ifs with form_nonneg_of_mem
    · simp only [norm_zero]; positivity
    by_cases hd : ∀ j, (M : ℤ) ∣ n j
    · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
        by_contra hcon; push Not at hcon; exact form_nonneg_of_mem (funext hcon)
      have h_loc_17493 : (M : ℝ) ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 := by
        have h1 : (M : ℤ) ≤ |n j| := Int.le_of_dvd (abs_pos.mpr hj) ((dvd_abs _ _).mpr (hd j))
        have h2 : (M : ℝ) ≤ |(n j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
        have h3 : (M : ℝ) ^ 2 ≤ (n j : ℝ) ^ 2 := by
          nlinarith [sq_abs (n j : ℝ), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
        exact h3.trans (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      have hpc : 0 ≤ Real.pi * c ^ 2 := by positivity
      calc ‖A n‖ ≤ ∑ b, ‖theta_series_term M τ (a0, b) n‖ := norm_sum_le _ _
        _ ≤ ∑ b : Fin g → Fin M, Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun b _ => h_loc_5629 b n
        _ = (M : ℝ) ^ g * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by simp
        _ ≤ (M : ℝ) ^ g * (ε * h n) := by
          gcongr
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left h_loc_17493 hpc]
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      rw [show A n = 0 from sum_theta_term_eq_zero_of_not_dvd hM τ n j hj, norm_zero]
      positivity
  have hbound : Summable fun n => (M : ℝ) ^ g * (ε * h n) := (hh.mul_left ε).mul_left _
  have polynomial_criterion_of_level_bounds : Summable fun n => ‖if n = 0 then 0 else A n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hbound
  have h_loc_15676 : (M : ℝ) ^ g / 2 ≤ ‖∑ b, theta_value_at_level M τ (a0, b)‖ := by
    rw [h_loc_3284, hA.tsum_eq_add_tsum_ite 0, h_ne_zero_861]
    set X := ∑' n, if n = 0 then 0 else A n
    have h1 : ‖X‖ ≤ (M : ℝ) ^ g * (ε * ∑' n, h n) := by
      calc ‖X‖ ≤ ∑' n, ‖if n = 0 then 0 else A n‖ := norm_tsum_le_tsum_norm polynomial_criterion_of_level_bounds
        _ ≤ ∑' n, (M : ℝ) ^ g * (ε * h n) := polynomial_criterion_of_level_bounds.tsum_le_tsum htail hbound
        _ = _ := by rw [tsum_mul_left, tsum_mul_left]
    have h3 : ‖(M : ℂ) ^ g‖ - ‖X‖ ≤ ‖(M : ℂ) ^ g + X‖ := by
      simpa using norm_sub_norm_le ((M : ℂ) ^ g) (-X)
    have h4 : ‖(M : ℂ) ^ g‖ = (M : ℝ) ^ g := by simp
    have hMg : 0 < (M : ℝ) ^ g := by positivity
    nlinarith
  by_contra hcon
  push Not at hcon
  have : ‖∑ b, theta_value_at_level M τ (a0, b)‖ < (M : ℝ) ^ g / 2 := by
    calc _ ≤ ∑ b, ‖theta_value_at_level M τ (a0, b)‖ := norm_sum_le _ _
      _ < ∑ b : Fin g → Fin M, (1 / 2 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hcon (a0, b)
      _ = (M : ℝ) ^ g / 2 := by simp; ring
  linarith

theorem real_polynomial_coordinate_property : RealPolynomialCoordinates.theta_decay_at_explicit_cutoff := by
  intro g c hc M hM
  set S := ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hpc : 0 < Real.pi * c ^ 2 / 4 := by positivity
  set M₁ := ⌊2 * S / (Real.pi * c ^ 2 / 4)⌋₊ + 1 with h_arg_8196
  have hM₁ : 2 * S / (Real.pi * c ^ 2 / 4) < M₁ := by
    rw [h_arg_8196]; push_cast; exact Nat.lt_floor_add_one _
  have h_loc_13319 : RealPolynomialCoordinates.polynomial_cutoff g c = M₁ + 1 := rfl
  rw [h_loc_13319] at hM
  have first_period_eq : 0 < M := by omega
  have submodule_integrality : Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2)) * S ≤ 1 / 2 := by
    set y := Real.pi * c ^ 2 / 4 * M ^ 2
    have hy : 2 * S ≤ y := by
      have h1 : 2 * S ≤ Real.pi * c ^ 2 / 4 * M₁ := by
        rw [div_lt_iff₀ hpc] at hM₁; linarith
      have h2 : (M₁ : ℝ) ≤ (M : ℝ) ^ 2 := by
        have : (M₁ : ℝ) + 1 ≤ M := by exact_mod_cast hM
        nlinarith
      have h_loc_14963 : y = Real.pi * c ^ 2 / 4 * M ^ 2 := rfl
      nlinarith [mul_le_mul_of_nonneg_left h2 hpc.le]
    have hy0 : 0 < y := by positivity
    have he : Real.exp (-y) * (y + 1) ≤ 1 := by
      calc Real.exp (-y) * (y + 1) ≤ Real.exp (-y) * Real.exp y :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-y)]
  set G : Der_100 g M → ℝ := fun ch => ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2 *
    ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2))
  have hne_106 : ∀ ch, 0 ≤ G ch := fun ch => tsum_nonneg fun _ => (Real.exp_pos _).le
  set C0 := max 1 (∑ ch, G ch)
  have analytic_geometry : 1 ≤ C0 := le_max_left _ _
  have analytic_polynomial_condition_13 : ∀ ch, G ch ≤ C0 := fun ch =>
    (Finset.single_le_sum (fun ch _ => hne_106 ch) (Finset.mem_univ ch)).trans (le_max_right _ _)
  set N := Fintype.card (Der_100 g M)
  have : Nonempty (Fin M) := ⟨⟨0, first_period_eq⟩⟩
  have hN : N ≠ 0 := Fintype.card_ne_zero
  refine ⟨C0 ^ N, min (1 / 2) (Real.pi * c / 32), by positivity, fun τ _ hτ => ?_⟩
  have noe_100 : ∀ ch, ‖theta_value_at_level M τ ch‖ ≤ C0 := by
    intro ch
    have := norm_theta_value_le_exp (r := 0) hc hτ ch (fun _ _ => sq_nonneg _)
    simp only [mul_zero, zero_div, zero_mul, neg_zero, Real.exp_zero, one_mul] at this
    exact this.trans (analytic_polynomial_condition_13 ch)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, h⟩ := gaussian_decay_of_period_bound hc first_period_eq submodule_integrality hτ
    exact ⟨ch, (min_le_left _ _).trans h⟩
  · exact fun ch => (noe_100 ch).trans (le_self_pow₀ analytic_geometry hN)
  · intro T hT
    have trace_bound_of_entry_bounds : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => hc.le.trans (hτ.1 i)
    obtain ⟨cs, h_arg_13559, h_mem_1036⟩ := hT.2.surjOn
      (show ((fun _ => 1, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
        {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    have hq := hT.1 cs h_arg_13559
    have hr : ∀ i (k : ℤ), 1 / 16 ≤ ((k : ℝ) + ((cs.1 i : ℕ) : ℝ) / M) ^ 2 := by
      intro i k
      have hodd : 4 * (cs.1 i : ℕ) / M % 2 = 1 := congrFun (congrArg Prod.fst h_mem_1036) i
      exact sixteenth_le_shifted_sq first_period_eq (cs.1 i) (hq i).1 hodd k
    have h_loc_6437 := norm_theta_value_le_exp hc hτ cs hr
    set E := Real.exp (-(Real.pi * (c * (1 / 16) / 2 * ∑ i, (τ i i).im)))
    have hE : E ≤ Real.exp (-(min (1 / 2) (Real.pi * c / 32) * ∑ i, (τ i i).im)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (Real.pi * c / 32)) trace_bound_of_entry_bounds
      linarith
    have height_bound_prod : eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T) = ∏ ch ∈ T, theta_value_at_level M τ ch := by
      simp [rank_condition_polynomial_1, period_coordinate_value]
    rw [height_bound_prod, norm_prod, ← Finset.mul_prod_erase T _ h_arg_13559]
    have h_mem_588 : ∏ ch ∈ T.erase cs, ‖theta_value_at_level M τ ch‖ ≤ C0 ^ (T.erase cs).card := by
      rw [← Finset.prod_const]
      gcongr with ch
      exact noe_100 ch
    have hcard : (T.erase cs).card + 1 ≤ N := by
      rw [Finset.card_erase_add_one h_arg_13559]; exact Finset.card_le_univ T
    calc ‖theta_value_at_level M τ cs‖ * ∏ ch ∈ T.erase cs, ‖theta_value_at_level M τ ch‖
        ≤ (E * C0) * C0 ^ (T.erase cs).card := by
          gcongr
          exact h_loc_6437.trans (mul_le_mul_of_nonneg_left (analytic_polynomial_condition_13 cs) (Real.exp_pos _).le)
      _ = E * C0 ^ ((T.erase cs).card + 1) := by ring
      _ ≤ E * C0 ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_geometry hcard) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hE (by positivity)

end w_arith.AbelianHeights_1

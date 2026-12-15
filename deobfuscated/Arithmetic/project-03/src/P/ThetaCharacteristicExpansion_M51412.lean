module
public import P.FourierExpansionOne_M59217

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

namespace PolynomialChangeOfVariables_1

variable {g : ℕ}

def period_quadratic_form (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, u j * (τ j k).im * u k

theorem imaginary_form_eq_dot_product (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    period_quadratic_form τ u = star u ⬝ᵥ ((τ.map Complex.im) *ᵥ u) := by
  simp only [period_quadratic_form, dotProduct, mulVec, Matrix.map_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem imaginary_form_smul (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (u : Fin g → ℝ) :
    period_quadratic_form τ (r • u) = r ^ 2 * period_quadratic_form τ u := by
  simp only [period_quadratic_form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_sq_le_card_mul_norm_sq (u : Fin g → ℝ) : ∑ j, u j ^ 2 ≤ g * ‖u‖ ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin g)), u j ^ 2 ≤ ‖u‖ ^ 2 := by
    intro j _
    have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs (u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin g, ‖u‖ ^ 2 := Finset.sum_le_sum h
    _ = g * ‖u‖ ^ 2 := by simp

theorem exists_positive_lower_bound_im_form {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ u : Fin g → ℝ,
      l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, one_pos, fun u => by simp⟩
  have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < period_quadratic_form τ u := by
    intro u hu
    rw [imaginary_form_eq_dot_product]
    exact hτ.2.dotProduct_mulVec_pos hu
  have hcont : Continuous (period_quadratic_form τ) := by
    unfold period_quadratic_form
    fun_prop
  have eva_108 : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    simp [pi_norm_const]
  obtain ⟨u₀, h_mem_1062, stable_subspace_of_commuting_span⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn eva_108 hcont.continuousOn
  have h_ne_zero_150 : u₀ ≠ 0 := by
    rintro rfl
    simp at h_mem_1062
  set m := period_quadratic_form τ u₀ with hm
  have h_lt_203 : 0 < m := hpos u₀ h_ne_zero_150
  have h_lt_593 : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨m / g, div_pos h_lt_203 h_lt_593, fun u => ?_⟩
  change m / g * ∑ j, u j ^ 2 ≤ period_quadratic_form τ u
  by_cases hu : u = 0
  · subst hu
    simp [period_quadratic_form]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have wed_100 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ period_quadratic_form τ (‖u‖⁻¹ • u) := stable_subspace_of_commuting_span wed_100
  have h2 : period_quadratic_form τ u = ‖u‖ ^ 2 * period_quadratic_form τ (‖u‖⁻¹ • u) := by
    rw [imaginary_form_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have h3 := sum_sq_le_card_mul_norm_sq u
  rw [h2]
  calc m / g * ∑ j, u j ^ 2 ≤ m / g * (g * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos h_lt_203 h_lt_593).le
    _ = ‖u‖ ^ 2 * m := by field_simp
    _ ≤ ‖u‖ ^ 2 * period_quadratic_form τ (‖u‖⁻¹ • u) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem summable_prod_integer_coordinates {g : ℕ} (h : Fin g → ℤ → ℝ) (h0 : ∀ j n, 0 ≤ h j n)
    (hs : ∀ j, Summable (h j)) : Summable (fun n : Fin g → ℤ => ∏ j, h j (n j)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    have h_mem_588 := ih (fun j => h j.succ) (fun j n => h0 _ n) (fun j => hs _)
    have height_bound_prod := Summable.mul_of_nonneg (hs 0) h_mem_588 (fun n => h0 0 n)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine height_bound_prod.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_int_shifted_gaussian {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * ((n : ℝ) + a) ^ 2))) := by
  have hT : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|a| * c / Real.pi) hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  simp only [pow_zero, one_mul]
  rw [Real.exp_le_exp, Int.cast_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key : -Real.pi * (c / Real.pi * (n : ℝ) ^ 2 - 2 * (|a| * c / Real.pi) * |(n : ℝ)|) =
      -(c * ((n : ℝ) ^ 2 - 2 * |a| * |(n : ℝ)|)) := by
    field_simp
  rw [key, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith [sq_nonneg a]

theorem shifted_gaussian_estimate {l : ℝ} (hl : 0 < l) (α : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => (1 + ∑ j, ((n j : ℝ) + α j) ^ 2) *
      Real.exp (-(l * ∑ j, ((n j : ℝ) + α j) ^ 2))) := by
  have hbase : Summable (fun n : Fin g → ℤ => ∏ j, Real.exp (-(l / 2 * ((n j : ℝ) + α j) ^ 2))) :=
    summable_prod_integer_coordinates (fun j n => Real.exp (-(l / 2 * ((n : ℝ) + α j) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) fun j => summable_int_shifted_gaussian (half_pos hl) (α j)
  refine (hbase.mul_left (1 + 2 / l)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · have : 0 ≤ ∑ j, ((n j : ℝ) + α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [← Real.exp_sum]
    set s := ∑ j, ((n j : ℝ) + α j) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ j, -(l / 2 * ((n j : ℝ) + α j) ^ 2) = -(l / 2 * s) := by
      rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hsum]
    have e1 : Real.exp (-(l * s)) = Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * s)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : l / 2 * s ≤ Real.exp (l / 2 * s) := by
      have := Real.add_one_le_exp (l / 2 * s)
      linarith
    have spe_100 : s * Real.exp (-(l / 2 * s)) ≤ 2 / l := by
      have hx : Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) = 1 := by
        rw [← Real.exp_add]; simp
      have : l / 2 * s * Real.exp (-(l / 2 * s)) ≤ 1 := by
        calc l / 2 * s * Real.exp (-(l / 2 * s))
            ≤ Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) :=
              mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          _ = 1 := hx
      rw [le_div_iff₀ hl]
      nlinarith
    have finite_prime_condition_of_max_valuation_diff : Real.exp (-(l / 2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ l / 2 * s := by positivity
      linarith
    rw [e1]
    have hE := Real.exp_pos (-(l / 2 * s))
    nlinarith [mul_le_mul_of_nonneg_right spe_100 hE.le, mul_le_mul_of_nonneg_right finite_prime_condition_of_max_valuation_diff hE.le]

def upper_triangular_weight (p : upper_triangular_indices g) : ℤ := if p.1.1 = p.1.2 then 1 else 2

theorem sum_upper_triangular_eq_double_sum {R : Type*} [CommRing R] (f : Fin g → Fin g → R)
    (hf : ∀ j k, f j k = f k j) :
    ∑ p : upper_triangular_indices g, (upper_triangular_weight p : R) * f p.1.1 p.1.2 = ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : upper_triangular_indices g, (upper_triangular_weight p : R) * f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        ((if q.1 = q.2 then 1 else 2 : ℤ) : R) * f q.1 q.2 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2))
      (p := fun q => q.1 ≤ q.2) (by simp)]
    rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin g × Fin g => q.1 ≤ q.2)]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => ¬ q.1 ≤ q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        (if q.1 = q.2 then 0 else f q.1 q.2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp [h, lt_iff_le_and_ne]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> push_cast <;> ring

def shifted_lattice_coordinate {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

def triangular_exponent_vector {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) : upper_triangular_indices g → ℤ :=
  fun p => upper_triangular_weight p * shifted_lattice_coordinate c n p.1.1 * shifted_lattice_coordinate c n p.1.2

theorem lattice_index_admissible {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) :
    admissible_fourier_index (triangular_exponent_vector c n) := by
  intro x
  have h := sum_upper_triangular_eq_double_sum (R := ℝ)
    (fun j k => (shifted_lattice_coordinate c n j : ℝ) * x j * ((shifted_lattice_coordinate c n k : ℝ) * x k))
    (fun j k => by ring)
  have h2 : ∑ p : upper_triangular_indices g, (triangular_exponent_vector c n p : ℝ) * x p.1.1 * x p.1.2 =
      (∑ j, (shifted_lattice_coordinate c n j : ℝ) * x j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [triangular_exponent_vector]
    push_cast
    ring
  rw [h2]
  positivity

def derivation_lattice_coordinate_1 {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) : ℝ :=
  n j + ((c.1 j : ℕ) : ℝ) / M

theorem complex_lattice_vector_eq_cast_1 {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) :
    complex_lattice_vector_2 c n = fun j => ((derivation_lattice_coordinate_1 c n j : ℝ) : ℂ) := by
  funext j
  simp [complex_lattice_vector_2, derivation_lattice_coordinate_1]

theorem cast_lattice_numerator_eq_mul {M : ℕ} (hM : 0 < M) (c : Der_100 g M) (n : Fin g → ℤ)
    (j : Fin g) : ((shifted_lattice_coordinate c n j : ℤ) : ℂ) = M * complex_lattice_vector_2 c n j := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [shifted_lattice_coordinate, complex_lattice_vector_2]
  push_cast
  field_simp

theorem fourier_term_eq_quadratic_exp {M : ℕ} (hM : 0 < M) (c : Der_100 g M)
    (n : Fin g → ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    fourier_term (2 * M ^ 2) (triangular_exponent_vector c n) τ =
      exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := sum_upper_triangular_eq_double_sum (R := ℂ)
    (fun j k => (shifted_lattice_coordinate c n j : ℂ) * τ j k * shifted_lattice_coordinate c n k)
    (fun j k => by rw [hτ.apply j k]; ring)
  have hsum : ∑ p : upper_triangular_indices g, (triangular_exponent_vector c n p : ℂ) * τ p.1.1 p.1.2 =
      (M : ℂ) ^ 2 * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n) := by
    calc ∑ p : upper_triangular_indices g, (triangular_exponent_vector c n p : ℂ) * τ p.1.1 p.1.2
        = ∑ p : upper_triangular_indices g, (upper_triangular_weight p : ℂ) * ((shifted_lattice_coordinate c n p.1.1 : ℂ) *
            τ p.1.1 p.1.2 * shifted_lattice_coordinate c n p.1.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [triangular_exponent_vector]
          push_cast
          ring
      _ = ∑ j, ∑ k, (shifted_lattice_coordinate c n j : ℂ) * τ j k * shifted_lattice_coordinate c n k := h
      _ = (M : ℂ) ^ 2 * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n) := by
          simp only [cast_lattice_numerator_eq_mul hM, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  unfold fourier_term
  rw [hsum]
  congr 1
  push_cast
  field_simp

def lattice_fourier_coefficient {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

theorem lattice_coefficient_is_algebraic {M : ℕ} (hM : 0 < M) (c : Der_100 g M)
    (n : Fin g → ℤ) : IsAlgebraic ℚ (lattice_fourier_coefficient c n) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I *
      (complex_lattice_vector_2 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)) =
      ((∑ j, shifted_lattice_coordinate c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct, shifted_lattice_coordinate, complex_lattice_vector_2, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have ten_101 : lattice_fourier_coefficient c n ^ (M ^ 2) = 1 := by
    rw [lattice_fourier_coefficient, ← Complex.exp_nat_mul, key, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (M ^ 2) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by positivity) 1, ?_⟩
  simp [ten_101]

theorem norm_lattice_phase_eq_one {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) :
    ‖lattice_fourier_coefficient c n‖ = 1 := by
  have h : (complex_lattice_vector_2 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, derivation_lattice_coordinate_1 c n j * (((c.2 j : ℕ) : ℝ) / M) : ℝ) : ℂ) := by
    rw [complex_lattice_vector_eq_cast_1]
    simp [dotProduct]
  rw [lattice_fourier_coefficient, h, Complex.norm_exp]
  simp

theorem im_quadratic_form_real (τ : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im =
      ∑ j, ∑ k, r j * (τ j k).im * r k := by
  simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

theorem theta_characteristic_expansion {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    theta_value_at_level M τ c = ∑' n : Fin g → ℤ,
      exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)) * lattice_fourier_coefficient c n := by
  simp only [theta_value_at_level, the_102, lattice_fourier_coefficient, Pi.zero_apply, zero_add,
    ← Complex.exp_add]
  rfl

theorem is_algebraic_finite_tsum {N : Type*} (hN : Finite N) (d : N → ℂ)
    (hd : ∀ n, IsAlgebraic ℚ (d n)) : IsAlgebraic ℚ (∑' n, d n) := by
  have := Fintype.ofFinite N
  rw [tsum_fintype, is_algebraic_iff_mem_integral_closure]
  exact Subalgebra.sum_mem _ fun n _ => is_algebraic_iff_mem_integral_closure.mp (hd n)

theorem finite_lattice_index_fiber {M : ℕ} (hM : 0 < M) (c : Der_100 g M)
    (T : upper_triangular_indices g → ℤ) : Set.Finite {n : Fin g → ℤ | triangular_exponent_vector c n = T} := by
  let B : Fin g → ℤ := fun j => T ⟨(j, j), le_rfl⟩
  refine (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).finite_toSet.subset ?_
  intro n hn
  change triangular_exponent_vector c n = T at hn
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_coe]
  intro j
  have hdiag : shifted_lattice_coordinate c n j * shifted_lattice_coordinate c n j = B j := by
    simp [B, ← hn, triangular_exponent_vector, upper_triangular_weight]
  have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := by positivity
  have haM : ((c.1 j : ℕ) : ℤ) < M := by exact_mod_cast (c.1 j).isLt
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hsq : n j * n j ≤ B j := by
    rw [← hdiag]
    simp only [shifted_lattice_coordinate]
    rcases le_or_gt 0 (n j) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (show (0 : ℤ) ≤ -n j - 1 by omega)]
  have h1 := Int.le_self_sq (n j)
  have h2 := Int.le_self_sq (-n j)
  constructor <;> nlinarith

theorem norm_theta_term_le_gaussian {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {l : ℝ}
    (hl : ∀ u : Fin g → ℝ, l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k)
    (c : Der_100 g M) (n : Fin g → ℤ) :
    ‖exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n))‖ ≤
      Real.exp (-(Real.pi * l * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2)) := by
  rw [Complex.norm_exp, complex_lattice_vector_eq_cast_1]
  refine Real.exp_le_exp.mpr ?_
  have h := hl (derivation_lattice_coordinate_1 c n)
  have twisted_real_part_cosine_bound : (Real.pi * I * ((fun j => (derivation_lattice_coordinate_1 c n j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (derivation_lattice_coordinate_1 c n j : ℂ))).re =
      -(Real.pi * ∑ j, ∑ k, derivation_lattice_coordinate_1 c n j * (τ j k).im * derivation_lattice_coordinate_1 c n k) := by
    rw [← im_quadratic_form_real]
    simp [Complex.mul_re]
  rw [twisted_real_part_cosine_bound]
  nlinarith [Real.pi_pos]

theorem theta_term_gaussian_bound_1 {M : ℕ} {l : ℝ} (hl : 0 < l) (c : Der_100 g M) :
    Summable fun n : Fin g → ℤ => (1 + ∑ j, derivation_lattice_coordinate_1 c n j ^ 2) *
      Real.exp (-(Real.pi * l * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2)) :=
  shifted_gaussian_estimate (mul_pos Real.pi_pos hl) (fun j => ((c.1 j : ℕ) : ℝ) / M)

theorem theta_value_has_fourier_expansion {M : ℕ} (hM : 0 < M) (c : Der_100 g M) :
    ∃ e, has_fourier_expansion_2 (2 * M ^ 2) e (fun τ => theta_value_at_level M τ c) := by
  refine ⟨fun T => ∑' n : {n // triangular_exponent_vector c n = T}, lattice_fourier_coefficient c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // triangular_exponent_vector c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact lattice_index_admissible c n
  · intro T
    exact is_algebraic_finite_tsum (finite_lattice_index_fiber hM c T).to_subtype _
      fun n => lattice_coefficient_is_algebraic hM c n
  · intro τ hτ
    obtain ⟨l, hlo_200, hl⟩ := exists_positive_lower_bound_im_form hτ
    have h_loc_5629 : ∀ n, lattice_fourier_coefficient c n * fourier_term (2 * M ^ 2) (triangular_exponent_vector c n) τ =
        exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)) * lattice_fourier_coefficient c n := by
      intro n
      rw [fourier_term_eq_quadratic_exp hM c n hτ.1, mul_comm]
    have hs : Summable fun n => ‖lattice_fourier_coefficient c n * fourier_term (2 * M ^ 2)
        (triangular_exponent_vector c n) τ‖ := by
      refine (theta_term_gaussian_bound_1 hlo_200 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      rw [h_loc_5629, norm_mul, norm_lattice_phase_eq_one, mul_one]
      refine (norm_theta_term_le_gaussian hl c n).trans ?_
      have h0 : 0 ≤ ∑ j, derivation_lattice_coordinate_1 c n j ^ 2 := by positivity
      nlinarith [Real.exp_pos (-(Real.pi * l * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2))]
    refine summable_fourier_series_of_pullback _ _ τ hs ?_
    show HasSum _ (theta_value_at_level M τ c)
    rw [theta_characteristic_expansion]
    simp only [h_loc_5629] at hs ⊢
    exact hs.of_norm.hasSum

theorem upper_triangular_basis_quadratic_form (p : upper_triangular_indices g) (u : Fin g → ℂ) :
    u ⬝ᵥ upper_triangular_basis_matrix p *ᵥ u = 2 * u p.1.1 * u p.1.2 := by
  simp only [upper_triangular_basis_matrix, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  ring

theorem quadratic_form_add_smul (τ D : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (τ + t • D) *ᵥ u = u ⬝ᵥ τ *ᵥ u + t * (u ⬝ᵥ D *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem abs_mul_le_sum_sq (r : Fin g → ℝ) (j k : Fin g) : |r j * r k| ≤ ∑ i, r i ^ 2 := by
  have hj : r j ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  have hk : r k ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith [sq_nonneg (|r j| - |r k|), sq_abs (r j), sq_abs (r k)]

theorem lattice_coordinate_product_algebraic {M : ℕ} (hM : 0 < M) (c : Der_100 g M)
    (n : Fin g → ℤ) (j k : Fin g) : IsAlgebraic ℚ (complex_lattice_vector_2 c n j * complex_lattice_vector_2 c n k) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ = ((M : ℂ) ^ 2)⁻¹ := by simp
  have h : complex_lattice_vector_2 c n j * complex_lattice_vector_2 c n k = ((shifted_lattice_coordinate c n j * shifted_lattice_coordinate c n k : ℤ) :
      ℂ) * algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ := by
    rw [hq]
    push_cast
    rw [cast_lattice_numerator_eq_mul hM, cast_lattice_numerator_eq_mul hM]
    field_simp
  rw [h, is_algebraic_iff_mem_integral_closure]
  exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.algebraMap_mem _ _)

theorem theta_exponential_term {M : ℕ} (c : Der_100 g M) (p : upper_triangular_indices g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    HasSum (fun n : Fin g → ℤ => complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2 *
      (exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)) * lattice_fourier_coefficient c n))
      (period_upper_entry M τ c p) := by
  obtain ⟨l, hlo_200, hl⟩ := exists_positive_lower_bound_im_form hτ
  set D := upper_triangular_basis_matrix p
  let F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ (τ + t • D) *ᵥ complex_lattice_vector_2 c n)) * lattice_fourier_coefficient c n
  have hF : ∀ n, F n = fun t => exp (Real.pi * I * ((complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n) +
      t * (2 * complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2))) * lattice_fourier_coefficient c n := by
    intro n
    funext t
    simp only [F, quadratic_form_add_smul, D, upper_triangular_basis_quadratic_form]
  have hderiv : ∀ n, HasDerivAt (F n) (exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ
      complex_lattice_vector_2 c n)) * (Real.pi * I * (2 * complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2)) *
      lattice_fourier_coefficient c n) 0 := by
    intro n
    rw [hF n]
    have hG := (((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2)).const_add
      (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)).const_mul ((Real.pi : ℂ) * I)
    have := (hG.cexp).mul_const (lattice_fourier_coefficient c n)
    simpa using this
  have hbound : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) (l / 4), ‖F n t‖ ≤
      (1 + ∑ j, derivation_lattice_coordinate_1 c n j ^ 2) *
        Real.exp (-(Real.pi * (l / 2) * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2)) := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hS : 0 ≤ ∑ j, derivation_lattice_coordinate_1 c n j ^ 2 := by positivity
    have hB := abs_mul_le_sum_sq (derivation_lattice_coordinate_1 c n) p.1.1 p.1.2
    have hq := hl (derivation_lattice_coordinate_1 c n)
    have hti : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have twisted_real_part_cosine_bound : (Real.pi * I * ((complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n) +
        t * (2 * complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2))).re =
        -(Real.pi * ((∑ j, ∑ k, derivation_lattice_coordinate_1 c n j * (τ j k).im * derivation_lattice_coordinate_1 c n k) +
          t.im * (2 * (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2)))) := by
      rw [complex_lattice_vector_eq_cast_1, ← im_quadratic_form_real]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hF n, norm_mul, norm_lattice_phase_eq_one, mul_one, Complex.norm_exp, twisted_real_part_cosine_bound]
    have height_bound_prod : -(‖t‖ * (2 * |derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2|)) ≤
        t.im * (2 * (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2)) := by
      have := abs_mul t.im (2 * (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2))
      have h2 := neg_abs_le (t.im * (2 * (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2)))
      rw [this, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2)]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(Real.pi * ((∑ j, ∑ k, derivation_lattice_coordinate_1 c n j * (τ j k).im *
        derivation_lattice_coordinate_1 c n k) + t.im * (2 * (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2))))) ≤
        Real.exp (-(Real.pi * (l / 2) * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖t‖ * (2 * |derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2|) ≤
          l / 2 * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2 := by
        have := norm_nonneg t
        nlinarith [abs_nonneg (derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2)]
      nlinarith [Real.pi_pos]
    refine parabolic_lie_automorphism_exp_of_nilpotent_ad.trans ?_
    nlinarith [Real.exp_pos (-(Real.pi * (l / 2) * ∑ j, derivation_lattice_coordinate_1 c n j ^ 2))]
  have hdiff : ∀ n, Differentiable ℂ (F n) := by
    intro n
    rw [hF n]
    fun_prop
  have hsum := hasSum_deriv_of_summable_norm (theta_term_gaussian_bound_1 (half_pos hlo_200) c)
    (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball hbound
    (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 4))
  have h_loc_24287 : (fun w => ∑' n, F n w) = fun t => theta_value_at_level M (τ + t • D) c := by
    funext t
    rw [theta_characteristic_expansion]
  rw [h_loc_24287] at hsum
  have h2 := hsum.div_const (2 * Real.pi * I)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert h2 using 1
  all_goals first
    | rfl
    | (funext n
       rw [(hderiv n).deriv]
       field_simp)

theorem fourier_expansion_period_entry {M : ℕ} (hM : 0 < M) (c : Der_100 g M)
    (p : upper_triangular_indices g) :
    ∃ e, has_fourier_expansion_2 (2 * M ^ 2) e (fun τ => period_upper_entry M τ c p) := by
  refine ⟨fun T => ∑' n : {n // triangular_exponent_vector c n = T},
    complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2 * lattice_fourier_coefficient c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // triangular_exponent_vector c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact lattice_index_admissible c n
  · intro T
    refine is_algebraic_finite_tsum (finite_lattice_index_fiber hM c T).to_subtype _
      fun n => ?_
    rw [is_algebraic_iff_mem_integral_closure]
    exact Subalgebra.mul_mem _
      (is_algebraic_iff_mem_integral_closure.mp (lattice_coordinate_product_algebraic hM c n _ _))
      (is_algebraic_iff_mem_integral_closure.mp (lattice_coefficient_is_algebraic hM c n))
  · intro τ hτ
    obtain ⟨l, hlo_200, hl⟩ := exists_positive_lower_bound_im_form hτ
    have h_loc_5629 : ∀ n, complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2 * lattice_fourier_coefficient c n *
        fourier_term (2 * M ^ 2) (triangular_exponent_vector c n) τ =
        complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2 *
          (exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)) * lattice_fourier_coefficient c n) := by
      intro n
      rw [fourier_term_eq_quadratic_exp hM c n hτ.1]
      ring
    have hs : Summable fun n => ‖complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2 * lattice_fourier_coefficient c n *
        fourier_term (2 * M ^ 2) (triangular_exponent_vector c n) τ‖ := by
      refine (theta_term_gaussian_bound_1 hlo_200 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      have hw : ‖complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2‖ =
          |derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2| := by
        rw [complex_lattice_vector_eq_cast_1]
        simp [abs_mul]
      rw [h_loc_5629, norm_mul _ (exp _ * lattice_fourier_coefficient c n), hw, norm_mul, norm_lattice_phase_eq_one, mul_one]
      have hB := abs_mul_le_sum_sq (derivation_lattice_coordinate_1 c n) p.1.1 p.1.2
      have hE := norm_theta_term_le_gaussian hl c n
      have hS : 0 ≤ ∑ j, derivation_lattice_coordinate_1 c n j ^ 2 := by positivity
      have hN := norm_nonneg (exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n)))
      calc |derivation_lattice_coordinate_1 c n p.1.1 * derivation_lattice_coordinate_1 c n p.1.2| *
            ‖exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n))‖
          ≤ (1 + ∑ j, derivation_lattice_coordinate_1 c n j ^ 2) *
            ‖exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n))‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    refine summable_fourier_series_of_pullback (L := 2 * M ^ 2)
      (fun n => complex_lattice_vector_2 c n p.1.1 * complex_lattice_vector_2 c n p.1.2 * lattice_fourier_coefficient c n)
      (triangular_exponent_vector c) τ hs ?_
    show HasSum _ (period_upper_entry M τ c p)
    simp only [h_loc_5629]
    exact theta_exponential_term c p hτ

end PolynomialChangeOfVariables_1

end w_arith.AbelianHeights_1

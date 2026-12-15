module
public import P.FourierCoefficientEqZeroOfNotTriangula_M21756
public import P.ExistsThetaValueNormGeHalf_M92465
public import P.DistLeOfApproximatesLinear_M35967
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def extended_coordinate_tuple (t : upper_triangular_indices g → ℂ) (s : ℂ) : polynomial_grid g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * upper_triangular_weight_1 g p

private theorem sum_upper_triangular_weight (f : upper_triangular_indices g → ℝ) :
    ∑ p, upper_triangular_weight_1 g p * f p = ∑ j, f (diagonal_index j) / 2 := by
  symm
  refine Fintype.sum_of_injective diagonal_index (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [diagonal_index] using congrArg (fun p : upper_triangular_indices g => p.1.1) h
  · have eva_108 : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [upper_triangular_weight_1, eva_108]
  · simp [upper_triangular_weight_1, diagonal_index]
    ring

private theorem sum_triangular_weights_eq_half (m : upper_triangular_indices g → ℤ) :
    ∑ p, (m p : ℂ) * (upper_triangular_weight_1 g p : ℂ) = (triangular_index_weight_1 m : ℂ) / 2 := by
  have h : ∑ p, upper_triangular_weight_1 g p * (m p : ℝ) = (triangular_index_weight_1 m : ℝ) / 2 := by
    rw [sum_upper_triangular_weight, triangular_index_weight_1, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem imaginary_quadratic_form_lower_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : period_matrix_bound_1 c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem imaginary_quadratic_form_diagonal_shift (t : upper_triangular_indices g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrix_of_coordinates (extended_coordinate_tuple t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (symmetric_matrix_of_upper t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : matrix_of_coordinates (extended_coordinate_tuple t s) = symmetric_matrix_of_upper fun p => t p + s * upper_triangular_weight_1 g p := rfl
  rw [hb, imaginary_quadratic_form_eq_sum, imaginary_quadratic_form_eq_sum]
  have h1 : ∀ p, (t p + s * upper_triangular_weight_1 g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (upper_triangular_weight_1 g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, sum_upper_triangular_weight]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diagonal_index]
  ring

private theorem extended_tuple_mem_domain {c : ℝ} (hc : 0 < c) {t : upper_triangular_indices g → ℂ} (ht : period_matrix_bound_1 c (symmetric_matrix_of_upper t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : extended_coordinate_tuple t s ∈ complex_coordinate_domain g := by
  change Siegel_1 (symmetric_matrix_of_upper fun p => t p + s * upper_triangular_weight_1 g p)
  refine (siegel_iff_positive_quadratic_form _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (matrix_of_coordinates (extended_coordinate_tuple t s)).map Complex.im *ᵥ x := by
    rw [imaginary_quadratic_form_diagonal_shift]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := imaginary_quadratic_form_lower_bound hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (imaginary_quadratic_form_eq_sum _ x)
  exact key

private theorem triangular_exponential_factorization (M d : ℕ) (m : upper_triangular_indices g → ℤ) (t : upper_triangular_indices g → ℂ) (s : ℂ) :
    theta_exponential_summand M d m (extended_coordinate_tuple t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((triangular_index_weight_1 m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (upper_triangular_weight_1 g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (upper_triangular_weight_1 g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [theta_exponential_summand, extended_coordinate_tuple, Option.elim, one_pow, one_mul]
  rw [hsum, sum_triangular_weights_eq_half, ← exp_add]
  congr 1
  ring

private theorem norm_theta_value_le_exp {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : Der_100 g M) :
    ‖theta_value_at_level M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (gaussian_lattice_product_bound 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := summable_norm_theta_derivative 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖weighted_degree_1 0 (fun j => n j + b j) * theta_series_lattice_term τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : weighted_degree_1 (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [weighted_degree_1]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, norm_theta_term_1, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [theta_value_at_level, theta_value_eq_zero_shift, theta_partial_derivative, theta_multiderivative_term]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem has_sum_two_sided_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if 0 ≤ n then r ^ n.toNat else r ^ (-n - 1).toNat) (2 * (1 - r)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    simp
  · convert hg using 1
    funext k
    have hk : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [hk, ↓reduceIte]
    congr 1
    omega

private theorem gaussian_le_geometric_1 {a b : ℝ} (ha : 0 < a) (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
    Real.exp (-a * (b + n) ^ 2) ≤
      if 0 ≤ n then Real.exp (-a) ^ n.toNat else Real.exp (-a) ^ (-n - 1).toNat := by
  have key : ∀ k : ℕ, (k : ℝ) ≤ |b + n| → Real.exp (-a * (b + n) ^ 2) ≤ Real.exp (-a) ^ k := by
    intro k hk
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : (k : ℝ) ^ 2 ≤ (b + n) ^ 2 := by
      rw [← sq_abs (b + n)]
      exact pow_le_pow_left₀ k.cast_nonneg hk 2
    nlinarith
  split_ifs with hn
  · refine key _ ?_
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc, abs_of_nonneg (by linarith)]
    linarith
  · refine key _ ?_
    have hn' : n ≤ -1 := by omega
    have hc : (((-n - 1).toNat : ℕ) : ℝ) = -n - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega)
      exact_mod_cast h
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [hc, abs_of_nonpos (by linarith)]
    linarith

private theorem shifted_gaussian_lattice_sum_le {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := has_sum_two_sided_geometric hr0 hr1
  have h_loc_5629 : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [h_loc_5629]
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := s.biUnion fun n => Finset.univ.image n with hT
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    exact fun j => Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  calc ∑ n ∈ s, ∏ j, Real.exp (-a * (b j + n j) ^ 2)
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), ∏ j, Real.exp (-a * (b j + n j) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ j, ∑ k ∈ T, Real.exp (-a * (b j + k) ^ 2) :=
        (Finset.prod_univ_sum (fun _ => T) fun j k => Real.exp (-a * (b j + k) ^ 2)).symm
    _ ≤ ∏ _j : Fin g, 2 * (1 - Real.exp (-a))⁻¹ := by
        gcongr with j
        refine (Finset.sum_le_sum fun k _ => gaussian_le_geometric_1 ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem geometric_factor_le_reciprocal_bound {a : ℝ} (ha : 0 < a) :
    2 * (1 - Real.exp (-a))⁻¹ ≤ 2 + 2 / a := by
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have h := Real.add_one_le_exp a
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-a)]
  have hpos : 0 < 1 - Real.exp (-a) := by nlinarith [Real.exp_pos (-a)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have h3 : (2 + 2 / a) * (1 - Real.exp (-a)) = 2 + 2 * (1 - Real.exp (-a) * (1 + a)) / a := by
    field_simp
    ring
  have h4 : 0 ≤ 2 * (1 - Real.exp (-a) * (1 + a)) / a := div_nonneg (by linarith) ha.le
  rw [h3]
  linarith

private theorem scaled_gaussian_lattice_sum_le {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : Der_100 g M) :
    ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * (c ^ 2 / 2)) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) ≤
      (2 + 2 / c ^ 2) ^ g := by
  have ha : 0 < Real.pi * (c ^ 2 / 2) := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ j, 0 ≤ ((a.1 j : ℕ) : ℝ) / M ∧ ((a.1 j : ℕ) : ℝ) / M ≤ 1 := by
    intro j
    refine ⟨by positivity, (div_le_one hMr).2 ?_⟩
    exact_mod_cast (a.1 j).isLt.le
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 / 2))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr : 0 ≤ 2 * (1 - Real.exp (-(Real.pi * (c ^ 2 / 2))))⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2 hr1.le))
  refine (shifted_gaussian_lattice_sum_le ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (geometric_factor_le_reciprocal_bound ha).trans ?_
  have nor_101 : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) nor_101 h
  linarith

private theorem fourier_vanishing_point_estimate {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : uniform_parameter_and_period_bounds g c M)
    (H : polynomial_index_space_1 g) (B e : ℕ) (S : ℝ) (x₀ : complex_coordinate_domain g) (hH : defined_over_with_bound ⊤ M H)
    (hB : ∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : period_matrix_bound_1 c (matrix_of_coordinates x₀.1)) (eva_108 : H.1 x₀ ≠ 0)
    (hei_109 : S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (height_linear_forms_le : ∀ (s : ℂ) (hs : extended_coordinate_tuple (fun p => x₀.1 (some p)) s ∈ complex_coordinate_domain g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_constant M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with h_arg_10403
  have hc₀ : 0 < c₀ := by rw [h_arg_10403]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ∃ a : Der_100 g M, c₀ ≤ ‖theta_value_at_level M τ a‖ :=
    exists_theta_value_norm_ge_half_1 hM hA
  have h_loc_3178 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h_le_66 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have nor_101 : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have h_le_4666 : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have h_ne_zero_134 : 0 < ℓ := by positivity
  set t₀ : upper_triangular_indices g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : period_matrix_bound_1 c (symmetric_matrix_of_upper t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → extended_coordinate_tuple t₀ s ∈ complex_coordinate_domain g := fun s hs => extended_tuple_mem_domain hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (upper_triangular_indices g → ℤ) → ℕ, ∀ q, k q = (triangular_index_weight_1 q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (upper_triangular_indices g → ℤ) → ℂ, ∀ q, u q =
      fourier_coefficient_linear_map M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have h_loc_20943 : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have h_loc_5629 : ∀ s q, fourier_coefficient_linear_map M q.1 q.2 H * theta_exponential_summand M q.1 q.2 (extended_coordinate_tuple t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [triangular_exponential_factorization, hu, hQ]
    by_cases hq : fourier_coefficient_linear_map M q.1 q.2 H = 0
    · simp [hq]
    have trace_bound_of_entry_bounds : (B : ℤ) ≤ triangular_index_weight_1 q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : triangular_index_weight_1 q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (triangular_index_weight_1 q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have h_loc_22507 : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.theta_series_derivative_summable hM ⟨extended_coordinate_tuple t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (h_loc_5629 s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (h_loc_5629 s q).symm
  have com_102 : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (h_loc_22507 s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have h_loc_15732 : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [h_loc_15732]; linarith
  have h_lt_505 : 0 < ‖Q s₁‖ := by rw [h_loc_20943]; exact Real.exp_pos _
  have h_lt_894 : Real.exp ℓ < ‖Q s₁‖ := by
    rw [h_loc_20943, h_loc_15732, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have finite_family_of_valuation_bound : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((h_loc_22507 s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos h_lt_505 B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm finite_family_of_valuation_bound (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have h_loc_24398 : (⟨extended_coordinate_tuple t₀ 0, hmem 0 hm0⟩ : complex_coordinate_domain g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [extended_coordinate_tuple, ht₀]
  have h_ne_zero_368 : Q 0 = 1 := by rw [hQ]; simp
  have h_loc_3417 : H.1 x₀ = f 1 := by
    have h := com_102 0 hm0
    rwa [h_loc_24398, h_ne_zero_368, one_pow, one_mul] at h
  have h_le_7102 : ‖H.1 x₀‖ ≤ S * ‖fun a => (theta_constant M a).1 x₀‖ ^ e := by
    have h := height_linear_forms_le 0 (hmem 0 hm0)
    rwa [h_loc_24398] at h
  have h_lt_1189 : 0 < S := by
    have h_lt_1015 : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 eva_108
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (theta_constant M a).1 x₀)) e]
  have h_le_6055 : c₀ ≤ ‖fun a => (theta_constant M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (matrix_of_coordinates x₀.1) hS
    calc c₀ ≤ ‖theta_value_at_level M (matrix_of_coordinates x₀.1) a‖ := ha
      _ = ‖(theta_constant M a).1 x₀‖ := by rw [theta_coordinate_apply, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (theta_constant M a).1 x₀) a
  have h_loc_10690 : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (theta_constant M a).1 ⟨extended_coordinate_tuple t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs det_eq_weight_two_minor
    have h_ne_zero_861 : 0 ≤ A := zero_le_one.trans h_le_4666
    refine (pi_norm_le_iff_of_nonneg h_ne_zero_861).2 fun a => ?_
    rw [theta_coordinate_apply, show (⟨extended_coordinate_tuple t₀ s, hmem s hs⟩ : complex_coordinate_domain g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (matrix_of_coordinates (extended_coordinate_tuple t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [imaginary_quadratic_form_diagonal_shift]
      have h1 := imaginary_quadratic_form_lower_bound hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (norm_theta_value_le_exp hδ (hmem s hs) hY a).trans ?_
    exact scaled_gaussian_lattice_sum_le hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 h_ne_zero_134
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball h_lt_894
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with h_arg_579
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, h_arg_579]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self h_le_66]; ring
      rw [h, exp_log hw0]
    have h_loc_20622 : s.im = -(c ^ 2 / 2) := by
      rw [h_arg_579]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [h_loc_20622]; linarith
    have wed_100 := com_102 s hs
    rw [hQs] at wed_100
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨extended_coordinate_tuple t₀ s, hmem s hs⟩‖ := by
          rw [wed_100, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (theta_constant M a).1 ⟨extended_coordinate_tuple t₀ s, hmem s hs⟩‖ ^ e := height_linear_forms_le s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (h_loc_10690 s hs h_loc_20622.ge) e) h_lt_1189.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le h_le_6055 e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := hei_109
      _ = ‖f 1‖ := by rw [h_loc_3417]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have grading_compatibility_of_conjugation : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos h_le_4666
  have exh_100 := Real.log_le_log (by positivity) grading_compatibility_of_conjugation
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at exh_100
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ h_ne_zero_134]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have h_loc_12834 := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg h_loc_12834 he]

theorem uniform_fourier_vanishing_estimate {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : uniform_parameter_and_period_bounds g c M) : ∃ C : ℝ,
    ∀ (H : polynomial_index_space_1 g) (B e : ℕ) (S : ℝ) (x₀ : complex_coordinate_domain g), defined_over_with_bound ⊤ M H →
      (∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m H = 0) → x₀.1 none = 1 →
      period_matrix_bound_1 c (matrix_of_coordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : extended_coordinate_tuple (fun p => x₀.1 (some p)) s ∈ complex_coordinate_domain g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_constant M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS eva_108 hei_109 height_linear_forms_le =>
    fourier_vanishing_point_estimate hc hM hA H B e S x₀ hH hB hx₀ hS eva_108 hei_109 height_linear_forms_le⟩

def matrix_differential_bound (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * genus_matrix_size g ^ 2) ^ g) * M ^ 2 * genus_matrix_size g ^ 2 + 1

private theorem matrix_differential_estimate (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (genus_matrix_size g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (genus_matrix_size g : ℝ)) ^ 2 / 2)) ≤ (matrix_differential_bound g M : ℝ) := by
  have hD : (0 : ℝ) < genus_matrix_size g := Nat.cast_pos.2 (genus_matrix_size_pos g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (genus_matrix_size g : ℝ)) ^ 2 = 2 * (genus_matrix_size g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (genus_matrix_size g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (genus_matrix_size g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (genus_matrix_size g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (genus_matrix_size g : ℝ) ^ 2) ^ g with hA
  have h_loc_24386 : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (genus_matrix_size g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have h_loc_10225 : A / (1 / 2) = 2 * A := by ring
  have hle_124 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_le_7367 : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [h_loc_10225, abs_of_nonneg hle_124]
  have wed_100 : (matrix_differential_bound g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [matrix_differential_bound, hA, hX]
    push_cast
    ring
  rw [wed_100]
  have h_loc_6093 : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) h_loc_24386.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right h_loc_6093 h_loc_24386.le]

theorem normalized_period_matrix_bound {g M : ℕ} (hM : 0 < M) (hA : uniform_parameter_and_period_bounds g (1 / genus_matrix_size g) M) :
    ∀ (H : polynomial_index_space_1 g) (B e : ℕ) (S : ℝ) (x₀ : complex_coordinate_domain g), defined_over_with_bound ⊤ M H →
      (∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m H = 0) → x₀.1 none = 1 →
      period_matrix_bound_1 (1 / genus_matrix_size g) (matrix_of_coordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : extended_coordinate_tuple (fun p => x₀.1 (some p)) s ∈ complex_coordinate_domain g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_constant M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ matrix_differential_bound g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS eva_108 hei_109 height_linear_forms_le =>
    (fourier_vanishing_point_estimate (one_div_pos.2 (Nat.cast_pos.2 (genus_matrix_size_pos g))) hM hA H B e S x₀ hH hB hx₀ hS eva_108
      hei_109 height_linear_forms_le).trans (mul_le_mul_of_nonneg_right (matrix_differential_estimate g hM) (by positivity))

theorem fourier_vanishing_period_estimate (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : polynomial_index_space_1 g) (B e : ℕ) (S : ℝ) (x₀ : complex_coordinate_domain g), defined_over_with_bound ⊤ M H →
      (∀ d m, triangular_index_weight_1 m < B → fourier_coefficient_linear_map M d m H = 0) → x₀.1 none = 1 →
      period_matrix_bound_1 c (matrix_of_coordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (theta_constant M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : extended_coordinate_tuple (fun p => x₀.1 (some p)) s ∈ complex_coordinate_domain g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (theta_constant M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hc
  exact ⟨M₀, fun M hM first_period_eq => uniform_fourier_vanishing_estimate hc first_period_eq (h_loc_3537 M hM)⟩

end w_arith.AbelianHeights_1

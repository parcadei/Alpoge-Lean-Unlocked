import Mathlib
import P.ValuationEvalDegreeBound_M75267
import P.LieRepresentationOfAdjointGeneration_M68118

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology Metric

noncomputable def prime_quotient_substitution_relations (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def complex_derivative_factor (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def kernel_range_quotient (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / complex_derivative_factor r n j) ^ m

noncomputable def derivation_int_mul_1 (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (complex_derivative_factor r n j) * kernel_range_quotient r n j s

theorem scaled_power_eq (r : ℝ) (n j : ℕ) : complex_derivative_factor r n j = (r : ℂ) * prime_quotient_substitution_relations n ^ j := by
  rw [complex_derivative_factor, prime_quotient_substitution_relations, ← Complex.exp_nat_mul]; congr 2; ring

theorem is_primitive_root_substitution {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (prime_quotient_substitution_relations n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem norm_root_of_unity_pow {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖prime_quotient_substitution_relations n ^ j‖ = 1 := by
  rw [norm_pow, (is_primitive_root_substitution hn).norm'_eq_one hn.ne', one_pow]

theorem norm_circle_node {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖complex_derivative_factor r n j‖ = r := by
  rw [scaled_power_eq, norm_mul, norm_root_of_unity_pow hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem lagrange_basis_at_node {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    kernel_range_quotient r n j (complex_derivative_factor r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := is_primitive_root_substitution hn
  have h_loc_968 : prime_quotient_substitution_relations n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [kernel_range_quotient, scaled_power_eq, scaled_power_eq]
  have hq : (r : ℂ) * prime_quotient_substitution_relations n ^ k / ((r : ℂ) * prime_quotient_substitution_relations n ^ j) = prime_quotient_substitution_relations n ^ k / prime_quotient_substitution_relations n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : prime_quotient_substitution_relations n ^ j / prime_quotient_substitution_relations n ^ j = 1 := div_self (pow_ne_zero _ h_loc_968)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have eva_108 : prime_quotient_substitution_relations n ^ k / prime_quotient_substitution_relations n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ h_loc_968)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq eva_108]
    have ten_101 : (prime_quotient_substitution_relations n ^ k / prime_quotient_substitution_relations n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [ten_101]; simp

theorem interpolant_eq_at_circle_node (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    derivation_int_mul_1 φ r n (complex_derivative_factor r n k) = φ (complex_derivative_factor r n k) := by
  rw [derivation_int_mul_1, Finset.sum_eq_single k]
  · rw [lagrange_basis_at_node hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [lagrange_basis_at_node hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem norm_interpolation_weight_le {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖kernel_range_quotient r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [kernel_range_quotient, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / complex_derivative_factor r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / complex_derivative_factor r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, norm_circle_node hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / complex_derivative_factor r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem interpolation_norm_le (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (ind_103 : ∀ j : ℕ, j < n → ‖φ (complex_derivative_factor r n j)‖ ≤ ε) : ‖derivation_int_mul_1 φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [derivation_int_mul_1]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (complex_derivative_factor r n j) * kernel_range_quotient r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (ind_103 j (Finset.mem_range.1 hj)) (norm_interpolation_weight_le hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (ind_103 j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

open Complex Set Filter Topology Metric

theorem exists_index_of_pow_sub_eq_zero {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, complex_derivative_factor r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (is_primitive_root_substitution hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [scaled_power_eq, hω]; field_simp

theorem weierstrass_differentiability_property : residue_matrix_condition_6.WeierstrassPolynomials_1.A.arithmetic_derivative_bound := by
  intro φ M ε r n hn hr rea_104 hε hd hM ind_103 s hs
  have h_loc_9855 : ∀ j : ℕ, j < n → ‖φ (complex_derivative_factor r n j)‖ ≤ ε := ind_103
  have first_period_eq : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := derivation_int_mul_1 φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with finite_place_sum_of_projective_image
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have h_loc_13041 : Differentiable ℂ P := by
    rw [hP]; unfold derivation_int_mul_1 kernel_range_quotient; fun_prop
  have module_condition_of_valuation_and_aut : Differentiable ℂ sf := by rw [finite_place_sum_of_projective_image]; fun_prop
  have nonvanishing_on_closed_ball_of_frequently : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub h_loc_13041.differentiableOn
  have mem_bot_of_is_algebraic : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [nonvanishing_on_closed_ball_of_frequently]; exact hd.continuousOn.sub h_loc_13041.continuous.continuousOn
  have h_loc_13054 : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := exists_index_of_pow_sub_eq_zero hr hn hz
    simp only [hg, hP, interpolant_eq_at_circle_node φ hr hn hi, sub_self]
  have house_zero_2 : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨h_loc_13054 z hz, ?_⟩
    have has_deriv_at_radial_eval : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [finite_place_sum_of_projective_image]; exact (hasDerivAt_pow n z).sub_const _
    rw [has_deriv_at_radial_eval.deriv]
    have h_loc_8439 : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [finite_place_sum_of_projective_image, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ h_loc_8439)
  have h_loc_20819 : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [nonvanishing_on_closed_ball_of_frequently, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := h_loc_20819 z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have h_le_1179 := quotient_bound_of_simple_zeros isOpen_ball hgd module_condition_of_valuation_and_aut mem_bot_of_is_algebraic house_zero_2 hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have h_loc_22166 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have noe_100 : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖valuation_eval_degree_bound g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := h_loc_20819 z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [eval_eq_div_of_ne_zero hs0, norm_div]
    have h_ne_zero_105 : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        interpolation_norm_le φ hr hn (h_loc_22166 z hz.le) h_loc_9855
      linarith
    have log_height_le_of_size_bound := h_loc_20819 z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have h_mem_2166 : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [nonvanishing_on_closed_ball_of_frequently, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_le_1179 noe_100 h_mem_2166
  have h_loc_10914 : φ s = P s + sf s * valuation_eval_degree_bound g sf s := by
    rw [mul_regularized_quotient (h_loc_13054 s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine interpolation_norm_le φ hr hn (fun m _ => ?_) h_loc_9855
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have h_le_8047 : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have hlo_102 : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have height_bound_prod : ‖sf s * valuation_eval_degree_bound g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul h_le_8047 hq (norm_nonneg _) (by positivity)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, hlo_102]
  rw [h_loc_10914]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * valuation_eval_degree_bound g sf s‖ ≤ ‖P s‖ + ‖sf s * valuation_eval_degree_bound g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs height_bound_prod
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_one]; exact hfin

end residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_complex_differential_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.A.arithmetic_derivative_bound := residue_matrix_condition_6.WeierstrassPolynomials_1.ComplexDifferentiation_2.weierstrass_differentiability_property

end residue_matrix_condition_6.WeierstrassPolynomials_1

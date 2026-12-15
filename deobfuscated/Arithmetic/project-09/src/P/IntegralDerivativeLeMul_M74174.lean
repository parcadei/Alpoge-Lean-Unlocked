import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.CubicNormSqRemainderBound_M86090
import P.HyperbolicBoundNonneg_M55563

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w_arith.Hyperbolic_1

open ContinuousFiniteSums

variable {N : ℕ}

private def complex_directional_form (x v p q : Space_1 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (exists_bounded_radical_certificate x : ℂ) - 2 * (exists_bounded_radical_certificate p : ℂ) * (star x ⬝ᵥ v) / (exists_bounded_radical_certificate x : ℂ) ^ 2

private def mixed_directional_form (x v w p q u : Space_1 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (exists_bounded_radical_certificate x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (exists_bounded_radical_certificate x : ℂ) ^ 2 +
    2 * (exists_bounded_radical_certificate p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (exists_bounded_radical_certificate x : ℂ) ^ 3 - 2 * (exists_bounded_radical_certificate p : ℂ) * (star x ⬝ᵥ w) / (exists_bounded_radical_certificate x : ℂ) ^ 2

private def real_directional_form (x v p q : Space_1 N) (γ : ℂ) : ℝ :=
  (exists_bounded_radical_certificate (q - γ • x - (star x ⬝ᵥ v / (exists_bounded_radical_certificate x : ℂ)) • p) - measurable_fiber_integral_sum x v * exists_bounded_radical_certificate p) / exists_bounded_radical_certificate x

private lemma quadratic_quotient_expansion (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have height_pair_one : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_loc_2926 : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_loc_162 : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, h_loc_2926, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [height_pair_one, h_loc_2926, h_loc_162, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma wei_110 (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : Space_1 N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ exists_bounded_radical_certificate x → ‖t‖ ≤ s₀ →
      exists_bounded_radical_certificate (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
              exists_bounded_radical_certificate (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        exists_bounded_radical_certificate p / exists_bounded_radical_certificate x + (t * complex_directional_form x v p q γ).re + (t ^ 2 * mixed_directional_form x v w p q u γ).re +
          ‖t‖ ^ 2 * real_directional_form x v p q γ + K * ‖t‖ ^ 3 * (exists_bounded_radical_certificate p + exists_bounded_radical_certificate q + exists_bounded_radical_certificate u + exists_bounded_radical_certificate k + ‖γ‖ ^ 2) := by
  obtain ⟨A, h_arg_14139⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have h_ne_zero_861 : 0 ≤ A := by rw [h_arg_14139]; positivity
  obtain ⟨K', τ₀, hK', h_loc_6163, h_loc_3471⟩ :=
    ComplexSumBounds.cubic_numerator_bound (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min h_loc_6163 one_pos, ?_⟩
  intro x v w r p q u k γ t hx wed_100 hw hr h_le_8669 ht
  have mem_base_of_mem_dvr_localizations : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have h_loc_18777 : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have exc_101 : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : exists_bounded_radical_certificate x ≤ A := h_arg_14139 ▸ sum_sq_le_card_mul_norm_bound hx
  have h_loc_21909 : exists_bounded_radical_certificate v ≤ A := h_arg_14139 ▸ sum_sq_le_card_mul_norm_bound wed_100
  have h_loc_16518 : exists_bounded_radical_certificate w ≤ A := h_arg_14139 ▸ sum_sq_le_card_mul_norm_bound hw
  have hnr : exists_bounded_radical_certificate r ≤ A := h_arg_14139 ▸ sum_sq_le_card_mul_norm_bound hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := exists_bounded_radical_certificate p + exists_bounded_radical_certificate q + exists_bounded_radical_certificate u + exists_bounded_radical_certificate k + G with hS
  have hne_106 : 0 ≤ G := sq_nonneg _
  have hp0 := hyperbolic_bound_nonneg p
  have tan_101 := hyperbolic_bound_nonneg q
  have hu0 := hyperbolic_bound_nonneg u
  have matrix_comparison_of_local_data := hyperbolic_bound_nonneg k
  have hS0 : 0 ≤ S := by positivity
  have h_mem_251 : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_861
  have hγx : exists_bounded_radical_certificate (γ • x) ≤ G * A := by rw [quadratic_value_smul_eq_sq_mul]; exact mul_le_mul_of_nonneg_left hnx hne_106
  have h_loc_15973 : exists_bounded_radical_certificate (γ • v) ≤ G * A := by rw [quadratic_value_smul_eq_sq_mul]; exact mul_le_mul_of_nonneg_left h_loc_21909 hne_106
  have h_le_7830 : exists_bounded_radical_certificate (γ • w) ≤ G * A := by rw [quadratic_value_smul_eq_sq_mul]; exact mul_le_mul_of_nonneg_left h_loc_16518 hne_106
  have h_le_2152 : exists_bounded_radical_certificate ((t * γ) • r) ≤ G * A := by
    rw [quadratic_value_smul_eq_sq_mul, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * exists_bounded_radical_certificate r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this hne_106) hnr (hyperbolic_bound_nonneg r) (by positivity)
      _ = G * A := by ring
  have h1 : exists_bounded_radical_certificate (q - γ • x) ≤ 2 * exists_bounded_radical_certificate q + 2 * (G * A) := by linarith [radical_certificate_sub_le q (γ • x)]
  have h2 : exists_bounded_radical_certificate (u - γ • v) ≤ 2 * exists_bounded_radical_certificate u + 2 * (G * A) := by linarith [radical_certificate_sub_le u (γ • v)]
  have h3 : exists_bounded_radical_certificate (k - γ • w - (t * γ) • r) ≤ 4 * exists_bounded_radical_certificate k + 6 * (G * A) := by
    linarith [radical_certificate_sub_le (k - γ • w) ((t * γ) • r), radical_certificate_sub_le k (γ • w)]
  have h_le_13 : 0 ≤ A * S := mul_nonneg h_ne_zero_861 hS0
  have h_loc_6553 : exists_bounded_radical_certificate p + exists_bounded_radical_certificate (q - γ • x) + exists_bounded_radical_certificate (u - γ • v) + exists_bounded_radical_certificate (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have h_le_7885 : exists_bounded_radical_certificate p + exists_bounded_radical_certificate (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [hyperbolic_bound_nonneg (u - γ • v), hyperbolic_bound_nonneg (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at h_loc_3471
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = exists_bounded_radical_certificate (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (exists_bounded_radical_certificate p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * exists_bounded_radical_certificate (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have lie_adjoint_matrix := ComplexSumBounds.cubic_norm_sq_remainder_bound p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t mem_base_of_mem_dvr_localizations
  rw [← hN₃] at lie_adjoint_matrix
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = exists_bounded_radical_certificate (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (exists_bounded_radical_certificate x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * exists_bounded_radical_certificate v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have lie_derivation_defects := ComplexSumBounds.cubic_norm_sq_remainder_bound x v w r t mem_base_of_mem_dvr_localizations
  rw [← hd₃] at lie_derivation_defects
  have twisted_real_part_cosine_bound : ∀ z : ℂ, ∀ a b : Space_1 N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (exists_bounded_radical_certificate a + exists_bounded_radical_certificate b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_dot_le_sum_squares a b) (by positivity)
  have h_loc_16212 := twisted_real_part_cosine_bound t p (q - γ • x) 1
  have h_loc_14828 := twisted_real_part_cosine_bound t p (u - γ • v) 2
  have h_loc_14795 := twisted_real_part_cosine_bound t x v 1
  have h_loc_7727 := twisted_real_part_cosine_bound t x w 2
  simp only [pow_one] at h_loc_16212 h_loc_14795
  have height_affine_pair_le : 0 ≤ ‖t‖ ^ 3 := by positivity
  have h_loc_16547 : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := hyperbolic_bound_nonneg x
  have height_cons_one_le_sum := hyperbolic_bound_nonneg v
  obtain ⟨coordinate_sublattice_2, h_arg_5097⟩ : ∃ coordinate_sublattice_2 : ℝ, coordinate_sublattice_2 = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← h_arg_5097] at h_loc_6553 h_le_7885 hCS
  have hK1 : 8 * coordinate_sublattice_2 ≤ K₀ * S := by
    have e : K₀ * S = 8 * coordinate_sublattice_2 + 32 * (A * S) + S := by rw [hK₀, h_arg_5097]; ring
    rw [e]; linarith
  have h_le_2933 : 2 * coordinate_sublattice_2 ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : exists_bounded_radical_certificate p ≤ K₀ * S := by linarith
  have h_le_2848 : exists_bounded_radical_certificate p + exists_bounded_radical_certificate (q - γ • x) + exists_bounded_radical_certificate (u - γ • v) ≤ coordinate_sublattice_2 := by
    linarith [hyperbolic_bound_nonneg (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left h_le_7885 exc_101
  have h_le_2578 := mul_le_mul_of_nonneg_left h_le_2933 exc_101
  have par_101 := mul_le_mul_of_nonneg_left h_le_2848 h_loc_16547
  have h_loc_18744 := mul_le_mul_of_nonneg_left h_le_2933 h_loc_16547
  have thr_100 := mul_le_mul_of_nonneg_left h_loc_6553 height_affine_pair_le
  have h_loc_2018 := mul_le_mul_of_nonneg_left hK1 height_affine_pair_le
  have hxv : exists_bounded_radical_certificate x + exists_bounded_radical_certificate v ≤ 2 * A := by linarith
  have exists_normalized_moment_derivative := mul_le_mul_of_nonneg_left hxv exc_101
  have h_loc_21462 := mul_le_mul_of_nonneg_left hK2 exc_101
  have hxw : exists_bounded_radical_certificate v + 2 * (exists_bounded_radical_certificate x + exists_bounded_radical_certificate w) ≤ 5 * A := by linarith
  have has_deriv_at_linear_mul_difference := mul_le_mul_of_nonneg_left hxw h_loc_16547
  have h_le_8625 : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) h_loc_16547
  have h_le_7645 : exists_bounded_radical_certificate x + exists_bounded_radical_certificate v + exists_bounded_radical_certificate w + exists_bounded_radical_certificate r ≤ 4 * A := by linarith
  have hlo_173 := mul_le_mul_of_nonneg_left h_le_7645 height_affine_pair_le
  have h_loc_8346 : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) height_affine_pair_le
  obtain ⟨hpos, noe_100⟩ := h_loc_3471 (exists_bounded_radical_certificate p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * exists_bounded_radical_certificate (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (exists_bounded_radical_certificate x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * exists_bounded_radical_certificate v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 exc_101 h_loc_18777 h_le_8669
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine h_loc_16212.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_loc_16547, abs_of_nonneg (hyperbolic_bound_nonneg _)]
      have := mul_nonneg h_loc_16547 hp0
      have := mul_nonneg h_loc_16547 (hyperbolic_bound_nonneg (q - γ • x))
      linarith)
    (by refine lie_adjoint_matrix.trans ?_; linarith)
    (by refine h_loc_14795.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_loc_16547, abs_of_nonneg height_cons_one_le_sum]
      linarith)
    (by refine lie_derivation_defects.trans ?_; linarith)
  have hsum : exists_bounded_radical_certificate p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * exists_bounded_radical_certificate (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      exists_bounded_radical_certificate (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have h_loc_22266 : exists_bounded_radical_certificate x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * exists_bounded_radical_certificate v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      exists_bounded_radical_certificate (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, h_loc_22266] at noe_100
  have hx' : 0 < exists_bounded_radical_certificate x := hm.trans_le h_le_8669
  have h_loc_9611 : real_directional_form x v p q γ = (exists_bounded_radical_certificate (q - γ • x) + ‖star x ⬝ᵥ v / (exists_bounded_radical_certificate x : ℂ)‖ ^ 2 * exists_bounded_radical_certificate p -
      2 * (star x ⬝ᵥ v / (exists_bounded_radical_certificate x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (exists_bounded_radical_certificate x * exists_bounded_radical_certificate v - ‖star x ⬝ᵥ v‖ ^ 2) / exists_bounded_radical_certificate x ^ 2 * exists_bounded_radical_certificate p) / exists_bounded_radical_certificate x := by
    rw [real_directional_form, norm_sq_sub_smul]; rfl
  rw [complex_directional_form, mixed_directional_form, h_loc_9611, ← quadratic_quotient_expansion t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (exists_bounded_radical_certificate (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      exists_bounded_radical_certificate (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (exists_bounded_radical_certificate p / exists_bounded_radical_certificate x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / exists_bounded_radical_certificate x - exists_bounded_radical_certificate p * (2 * (t * (star x ⬝ᵥ v)).re) / exists_bounded_radical_certificate x ^ 2) +
        ((‖t‖ ^ 2 * exists_bounded_radical_certificate (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / exists_bounded_radical_certificate x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / exists_bounded_radical_certificate x ^ 2 +
          exists_bounded_radical_certificate p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / exists_bounded_radical_certificate x ^ 3 -
            (‖t‖ ^ 2 * exists_bounded_radical_certificate v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / exists_bounded_radical_certificate x ^ 2))))
  linarith


private lemma radical_le_dim_mul_norm_sq (v : Space_1 N) : exists_bounded_radical_certificate v ≤ N * ‖v‖ ^ 2 := by
  unfold exists_bounded_radical_certificate
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma analytic_frame_lower_bound {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → Space_1 N} {B L}
    (h : C.analytic_frame_condition T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ exists_bounded_radical_certificate (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have h_lt_325 : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (h_lt_325 i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (h_lt_325 i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have h_loc_17465 : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ exists_bounded_radical_certificate (X z) := norm_coord_sq_le_energy _

private lemma continuous_at_certificate_composition {f : ℂ → Space_1 N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => exists_bounded_radical_certificate (f x)) z :=
  continuous_complex_coordinate_function.continuousAt.comp hf

private lemma continuous_at_star_dot_product {f g : ℂ → Space_1 N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma analytic_frame_variation {X V W : ℂ → Space_1 N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_loc_24386 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < exists_bounded_radical_certificate (X z)) :
    ContinuousOn (fun z => complex_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => mixed_directional_form (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => real_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => complex_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => mixed_directional_form (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => real_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) z := by
    intro z hz
    have h0 : exists_bounded_radical_certificate (X z) ≠ 0 := (h_loc_24386 z hz).ne'
    have h_loc_23187 : (exists_bounded_radical_certificate (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have total_degree_X_and_coeff_le_one : ContinuousAt X z := (hX z hz).continuousAt
    have is_adic_complete_span_singleton : ContinuousAt V z := (hV z hz).continuousAt
    have bounded_projection_weight : ContinuousAt W z := (hW z hz).continuousAt
    have h_cont_33 : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have h_cont_11 : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have h_cont_27 : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have measure_element := continuous_at_certificate_composition total_degree_X_and_coeff_le_one
    have h_loc_8299 := continuous_at_certificate_composition h_cont_33
    have h_loc_15106 := continuous_at_star_dot_product total_degree_X_and_coeff_le_one is_adic_complete_span_singleton
    have h_loc_24921 := continuous_at_star_dot_product total_degree_X_and_coeff_le_one bounded_projection_weight
    have d1 := continuous_at_star_dot_product h_cont_33 (h_cont_11.sub (ca'.smul total_degree_X_and_coeff_le_one))
    have d2 := continuous_at_star_dot_product h_cont_33 (h_cont_27.sub (ca'.smul is_adic_complete_span_singleton))
    have cn : ContinuousAt (fun x => (exists_bounded_radical_certificate (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp measure_element
    have cp : ContinuousAt (fun x => (exists_bounded_radical_certificate (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp h_loc_8299
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold complex_directional_form
      exact ((continuousAt_const.mul d1).div cn h_loc_23187).sub
        (((continuousAt_const.mul cp).mul h_loc_15106).div (cn.pow 2) (pow_ne_zero 2 h_loc_23187))
    · unfold mixed_directional_form
      exact ((((continuousAt_const.mul d2).div cn h_loc_23187).sub
        (((continuousAt_const.mul d1).mul h_loc_15106).div (cn.pow 2) (pow_ne_zero 2 h_loc_23187))).add
        (((continuousAt_const.mul cp).mul (h_loc_15106.pow 2)).div (cn.pow 3) (pow_ne_zero 3 h_loc_23187))).sub
        (((continuousAt_const.mul cp).mul h_loc_24921).div (cn.pow 2) (pow_ne_zero 2 h_loc_23187))
    · unfold real_directional_form measurable_fiber_integral_sum
      refine ContinuousAt.div ?_ measure_element h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ h_loc_8299)
      · exact continuous_at_certificate_composition ((h_cont_11.sub (ca'.smul total_degree_X_and_coeff_le_one)).sub ((h_loc_15106.div cn h_loc_23187).smul h_cont_33))
      · exact ((measure_element.mul (continuous_at_certificate_composition is_adic_complete_span_singleton)).sub (h_loc_15106.norm.pow 2)).div (measure_element.pow 2) (pow_ne_zero 2 h0)
    · exact h_loc_8299.div measure_element h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma integrable_on_ball_of_continuous_on_closed_ball {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_deriv_sq_unit_ball {f : ℂ → Space_1 N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => exists_bounded_radical_certificate (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨integrable_on_ball_of_continuous_on_closed_ball (continuous_complex_coordinate_function.comp_continuousOn c),
    integrable_on_ball_of_continuous_on_closed_ball ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma integral_derivative_le_mul {T : ℝ} {f : ℂ → Space_1 N} (hf : analytic_growth_bound T f) :
    ∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := integrable_deriv_sq_unit_ball hf.1
  calc ∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => radical_le_dim_mul_norm_sq _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma circle_average_affine_combination (b : ℝ) (h_loc_15835 h_loc_17773 : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * h_loc_15835).re + (t ^ 2 * h_loc_17773).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * h_loc_15835 + t ^ 2 * h_loc_17773 with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * h_loc_15835).re + (t ^ 2 * h_loc_17773).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma analytic_frame_remainder {X V W R Y : ℂ → Space_1 N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have bounded_integral_weighted_coeff : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z bounded_integral_weighted_coeff).differentiableAt.hasDerivAt.add ((hV z bounded_integral_weighted_coeff).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z bounded_integral_weighted_coeff).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z bounded_integral_weighted_coeff).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma exponential_weight_sum_eq_ball_integral (a : ℂ → ℂ) (Y : ℂ → Space_1 N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    lattice_weight_sum (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv Y z - (t * deriv a z) • Y z) / exists_bounded_radical_certificate (Y z) := by
  unfold lattice_weight_sum
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, quadratic_value_smul_eq_sq_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma analytic_family_circle_estimate {ρ s : ℝ} {Y : ℂ → ℂ → Space_1 N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_lt_60 : s < ρ) :
    ContinuousOn (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → Space_1 N := fun p => Y p.1 p.2 with h_loc_13165
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have has_deriv_at_radial_eval : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => exists_bounded_radical_certificate (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / exists_bounded_radical_certificate (F q) with h_loc_7129
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have h_cont_98 : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (continuous_complex_coordinate_function.continuousAt.comp_continuousWithinAt (h_cont_98.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (continuous_complex_coordinate_function.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (radical_ne_zero_1 (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, h_loc_3918⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have h_lt_718 := hsub t ht
    simp only
    rw [exponential_weight_sum_eq_ball_integral a (Y t) t (fun z hz => (has_deriv_at_radial_eval t h_lt_718 z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [h_loc_7129, h_loc_13165, (has_deriv_at_radial_eval t h_lt_718 z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => h_loc_3918 (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem analytic_integrability_holds : analytic_derivative_condition_38 := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with h_loc_5267
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, h_loc_23040⟩ := wei_110 N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, h_lt_263⟩ := hs
  have h_lt_60 : s < ρ := lt_of_lt_of_le h_lt_263 (min_le_left _ _)
  have h_lt_279 : s ≤ s₀ := (lt_of_lt_of_le h_lt_263 ((min_le_right _ _).trans (min_le_left _ _))).le
  have h_le_313 : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le h_lt_263 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha h_loc_10277
  obtain ⟨h_le_5518, h_le_6741, h_loc_7283, h_ne_zero_1086⟩ := hF
  obtain ⟨h_loc_20638, W, R, h_le_6269, hR⟩ := hY
  have h_loc_24386 : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ exists_bounded_radical_certificate (X z) := fun z hz =>
    analytic_frame_lower_bound ⟨h_le_5518, h_le_6741, h_loc_7283, h_ne_zero_1086⟩ hz
  have h_lt_565 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < exists_bounded_radical_certificate (X z) := fun z hz => hm.trans_le (h_loc_24386 z hz)
  have hcont : ContinuousOn (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    analytic_family_circle_estimate (fun t ht z hz => ⟨(h_loc_20638 t ht z hz).1, (h_loc_20638 t ht z hz).2.1⟩) ha h_lt_60
  have hint : CircleIntegrable (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := analytic_frame_variation h_le_6741.1 hV.1 h_le_6269.1 ha h_lt_565
  set h_loc_15835 : ℂ := ∫ z in ball (0 : ℂ) 1, complex_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set h_loc_17773 : ℂ := ∫ z in ball (0 : ℂ) 1,
    mixed_directional_form (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := lattice_weight_sum X + s ^ 2 * (variation_norm X V a + η) with hb
  have eventually_det_norm_controls_sum : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => complex_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed_ball hc₁
  have hI₂ : IntegrableOn
      (fun z => mixed_directional_form (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed_ball hc₂
  have hI₃ : IntegrableOn (fun z => real_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed_ball hc₃
  have hI₀ : IntegrableOn (fun z => exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z)) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed_ball hc₀
  have h_integrable_69 : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    integrable_on_ball_of_continuous_on_closed_ball ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (lattice_weight_sum fun z => exp (-t * a z) • Y t z) ≤
      b + (t * h_loc_15835).re + (t ^ 2 * h_loc_17773).re := by
    intro t ht
    have polynomial_criterion_of_level_bounds : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have h_lt_718 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, polynomial_criterion_of_level_bounds]; exact h_lt_60
    obtain ⟨hRb, h_loc_2679, -, -⟩ := hR t h_lt_718
    have h_le_8416 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((h_loc_20638 t h_lt_718 z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [exponential_weight_sum_eq_ball_integral a (Y t) t h_le_8416 eventually_det_norm_controls_sum]
    have hIS := integrable_deriv_sq_unit_ball h_le_6741.1
    have h_loc_15771 := integrable_deriv_sq_unit_ball hV.1
    have h_le_4102 := integrable_deriv_sq_unit_ball h_le_6269.1
    have hIR := integrable_deriv_sq_unit_ball hRb.1
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv (Y t) z - (t * deriv a z) • Y t z) / exists_bounded_radical_certificate (Y t z) ≤
        exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) + (t * complex_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * mixed_directional_form (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * real_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (exists_bounded_radical_certificate (deriv X z) + exists_bounded_radical_certificate (deriv V z) + exists_bounded_radical_certificate (deriv W z) + exists_bounded_radical_certificate (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have bounded_integral_weighted_coeff := ball_subset_closedBall hz
      rw [analytic_frame_remainder t h_le_6741.1 hV.1 h_le_6269.1 hRb.1 h_loc_2679 hz, h_loc_2679 z bounded_integral_weighted_coeff]
      exact h_loc_23040 _ _ _ _ _ _ _ _ _ _ (h_le_6741.2.1 z bounded_integral_weighted_coeff) (hV.2.1 z bounded_integral_weighted_coeff) (h_le_6269.2.1 z bounded_integral_weighted_coeff) (hRb.2.1 z bounded_integral_weighted_coeff)
        (h_loc_24386 z bounded_integral_weighted_coeff) (polynomial_criterion_of_level_bounds ▸ h_lt_279)
    have twisted_real_part_cosine_bound : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv (Y t) z - (t * deriv a z) • Y t z) / exists_bounded_radical_certificate (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (exists_bounded_radical_certificate (deriv X z) / exists_bounded_radical_certificate (X z) +
            (t * complex_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * mixed_directional_form (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * real_directional_form (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (exists_bounded_radical_certificate (deriv X z) + exists_bounded_radical_certificate (deriv V z) + exists_bounded_radical_certificate (deriv W z) + exists_bounded_radical_certificate (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add h_loc_15771.1).add h_le_4102.1).add hIR.1).add h_integrable_69)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball exists_ad_nilpotent_eigenvector_of_row_pairings
      _ = lattice_weight_sum X + (t * h_loc_15835).re + (t ^ 2 * h_loc_17773).re + ‖t‖ ^ 2 * variation_norm X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv X z)) + (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv W z)) + (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, twisted_real_part_cosine_bound t _ hI₁, twisted_real_part_cosine_bound (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact h_loc_15771.1 | exact h_le_4102.1 | exact hIR.1 | exact h_integrable_69
            | exact hIS.1.add h_loc_15771.1 | exact (hIS.1.add h_loc_15771.1).add h_le_4102.1 | exact ((hIS.1.add h_loc_15771.1).add h_le_4102.1).add hIR.1
            | exact (((((hIS.1.add h_loc_15771.1).add h_le_4102.1).add hIR.1).add h_integrable_69)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * h_loc_15835).re + (t ^ 2 * h_loc_17773).re := by
          have h1 := integral_derivative_le_mul h_le_6741
          have h2 := integral_derivative_le_mul hV
          have h3 := integral_derivative_le_mul h_le_6269
          have h4 := integral_derivative_le_mul hRb
          rw [polynomial_criterion_of_level_bounds, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv X z)) + (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv W z)) + (∫ z in ball (0 : ℂ) 1, exists_bounded_radical_certificate (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have abv_100 : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left h_le_313 (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => lattice_weight_sum fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * h_loc_15835).re + (t ^ 2 * h_loc_17773).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := circle_average_affine_combination b h_loc_15835 h_loc_17773 s

end w_arith.Hyperbolic_1

import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric

theorem differentiable_finset_sum {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∑ i ∈ u, F i Z) := by
  have := Differentiable.sum (u := u) (A := F) (fun i _ => h i)
  convert this using 1
  ext Z
  simp [Finset.sum_apply]

theorem differentiable_finset_prod_2 {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∏ i ∈ u, F i Z) := by
  classical
  refine Finset.induction_on u (by simp only [Finset.prod_empty]; exact differentiable_const _) ?_
  intro a s ha ih
  simp only [Finset.prod_insert ha]
  exact (h a).mul ih

theorem differentiable_const_mul_entry {m : ℕ} (C : transform_compatible m ℂ) (A : (Fin m → ℂ) → transform_compatible m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (C * A Z) i j) := by
  simp only [Matrix.mul_apply]
  exact differentiable_finset_sum _ (fun l Z => C i l * A Z l j) (fun l => (hA l j).const_mul _)

theorem differentiable_mul_const_entry {m : ℕ} (C : transform_compatible m ℂ) (A : (Fin m → ℂ) → transform_compatible m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * C) i j) := by
  simp only [Matrix.mul_apply]
  exact differentiable_finset_sum _ (fun l Z => A Z i l * C l j) (fun l => (hA i l).mul_const _)

theorem differentiable_mul_entry {m : ℕ} (A B : (Fin m → ℂ) → transform_compatible m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (hB : ∀ i j, Differentiable ℂ (fun Z => B Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * B Z) i j) := by
  simp only [Matrix.mul_apply]
  exact differentiable_finset_sum _ (fun l Z => A Z i l * B Z l j) (fun l => (hA i l).mul (hB l j))

theorem differentiable_matrix_det {m : ℕ} (A : (Fin m → ℂ) → transform_compatible m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) : Differentiable ℂ (fun Z => (A Z).det) := by
  simp only [Matrix.det_apply']
  exact differentiable_finset_sum _ (fun σ Z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A Z (σ i) i)
    (fun σ => (differentiable_finset_prod_2 _ (fun i Z => A Z (σ i) i) (fun i => hA _ _)).const_mul _)

theorem differentiable_ad_entry (D : IsHypersurfacePresentation) (i j : Fin D.n) : Differentiable ℂ (fun Z : complex_coordinate_condition D.n ℂ => ad D.L ℂ Z i j) := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact differentiable_finset_sum _ (fun l Z => Z l * ((D.L.c l).map (Int.cast : ℤ → ℂ)) i j) (fun l => (differentiable_apply l).mul_const _)

theorem differentiable_period_matrix_entry (D : IsHypersurfacePresentation) (i j : Fin D.n) : Differentiable ℂ (fun Z : complex_coordinate_condition D.n ℂ => D.e2 Z i j) := by
  have h2 : ∀ i j, Differentiable ℂ (fun Z : complex_coordinate_condition D.n ℂ => (ad D.L ℂ Z ^ 2) i j) := by
    intro i j
    simp only [sq]
    exact differentiable_mul_entry _ _ (differentiable_ad_entry D) (differentiable_ad_entry D) i j
  simp only [IsHypersurfacePresentation.e2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_const _).add (differentiable_ad_entry D i j)).add ((h2 i j).const_mul _)

theorem differentiable_germ_automorphy_factor (D : IsHypersurfacePresentation) (M : transform_compatible D.n ℂ) : D.DifferentiablePointGerm (fun x => D.automorphy_factor_pow_ne_zero_and_continuous M x) := by
  refine ⟨fun Z => (D.exi_101 D.y₀ * M * D.e2 Z * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)).det, ?_, fun y _ => rfl⟩
  apply Differentiable.differentiableOn
  apply differentiable_matrix_det
  intro i j
  simp only [Matrix.add_apply]
  exact (differentiable_mul_const_entry _ _ (differentiable_const_mul_entry _ _ (differentiable_period_matrix_entry D)) i j).add (differentiable_const _)

theorem kernel_power_estimate (D : IsHypersurfacePresentation) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (x y : complex_coordinate_condition D.n ℝ)
    (blo_104 : D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ≠ 0) (hg : 0 < analytic_on_complex_ball.sum_100 D y) :
    isi_100 D k f x = ‖f x * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ k / ((√(analytic_on_complex_ball.sum_100 D y ^ k) : ℝ) : ℂ)‖ * √(lie_representation_of_adjoint_generation D x y ^ k) := by
  have h_loc_16021 : 0 < ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ := norm_pos_iff.2 blo_104
  have hgx : 0 ≤ analytic_on_complex_ball.sum_100 D x := by
    show 0 ≤ ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) x‖
    exact norm_nonneg _
  have hs : 0 < √(analytic_on_complex_ball.sum_100 D y ^ k) := Real.sqrt_pos.2 (pow_pos hg k)
  unfold isi_100 lie_representation_of_adjoint_generation
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [div_pow, mul_pow, Real.sqrt_div' _ (pow_nonneg (sq_nonneg ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖) k),
    Real.sqrt_mul (pow_nonneg hgx k),
    show (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ ^ 2) ^ k = (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ ^ k) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) k)]
  field_simp

theorem one_add_inv_pow_mul_le_three_pow (c₀ k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ (c₀ * k) ≤ 3 ^ c₀ := by
  have h_le_3296 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by
    have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h2 c₀

theorem one_sub_mul_le_inv_pow (N : ℕ) {d : ℝ} (hd : 0 ≤ d) : 1 - N * d ≤ 1 / (1 + d) ^ N := by
  have h1 : (1 + d) ^ N ≤ Real.exp (N * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp d; linarith) N
  have h2 : Real.exp (-(N * d)) ≤ 1 / (1 + d) ^ N := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h3 := Real.add_one_le_exp (-(N * d))
  linarith

theorem domain_matrix_pos_def (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : (D.exists_exponential_summability x).PosDef := by
  have h1 : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset (homogeneous_system_of_integral_extension D.L) D.y₀ hx
  simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem hypersurface_quadratic_form_nonneg (D : IsHypersurfacePresentation) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D x v := by
  have h := (domain_matrix_pos_def D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [quadratic_forms_eq_sum_embeddings] using h

set_option maxHeartbeats 1000000 in
theorem differential_measure_bound_2 : differential_measure_condition_5 := by
  intro h_loc_5254 finite_fiber_closure_1 h_arg_14548 n
  obtain ⟨c₀, hc₀, hN⟩ := finite_fiber_closure_1 n
  obtain ⟨c₁, hc₁, hC⟩ := h_arg_14548 n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D h_exists_127 t k f r hRA h_loc_16547 hf hk hr noe_100 x hx y hy nonvanishing_on_closed_ball_of_frequently
  have h_loc_1261 : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [h_loc_1261]
  have h_loc_20036 : y ∈ D.X := hy.1
  have h_loc_23044 : x ∈ D.X := hx.1
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_14919 : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have h_loc_4143 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : isi_100 D k f x ≤ 1 := noe_100 x hx
  have hny : isi_100 D k f y ≤ 1 := noe_100 y hy
  have h_le_8679 : 0 ≤ isi_100 D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have h_loc_2109 : 0 ≤ isi_100 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases h_loc_15676 : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at h_loc_15676
  have integral_finset : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have h_le_7483 : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le integral_finset val_151
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right h_le_7483 hr
      _ < 1 := h_loc_15676
  have h_loc_4198 : (c₁ : ℝ) * k * r < 1 := by
    have h_loc_19548 : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_19548 h_lt_380.le) hr
      _ < 1 := h_loc_15676
  have h_loc_5812 : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right val_151 hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : PositiveTraceInvolution D t y := ⟨hRA, h_loc_16547, hy.2, h_loc_20036⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D h_exists_127 t y hInv
  have hdi_100 : deriv_div_sub_of_eigenvectors D y x ≤ r ^ 2 := nonvanishing_on_closed_ball_of_frequently.2
  have h_le_2253 : 0 ≤ deriv_div_sub_of_eigenvectors D y x := hypersurface_quadratic_form_nonneg D h_loc_20036 _
  have hsym : deriv_div_sub_of_eigenvectors D y x = deriv_div_sub_of_eigenvectors D x y := ((h_loc_5254 D y h_loc_20036).2.2.1 x h_loc_23044).2.2.1
  have h_loc_462 : (c₁ : ℝ) * deriv_div_sub_of_eigenvectors D y x < 1 := by
    have e1 : (c₁ : ℝ) * deriv_div_sub_of_eigenvectors D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left hdi_100 (by positivity)
    have e2 := mul_le_mul_of_nonneg_left h_loc_5812 (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.exists_theta_mem_mul_with_smul_identity.2 x hx h_loc_462
  have h_le_4882 : χ 0 = y := hch.exists_theta_mem_mul_with_smul_identity.1
  have h_loc_14538 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have h_le_5898 := hch.pt 0 h_loc_14538
  have h_loc_11997 := hch.pt a₀ ha₀
  have h_le_3275 : ‖a₀‖ ^ 2 ≤ c₁ * deriv_div_sub_of_eigenvectors D x y := by
    have := ((h_loc_11997.2.2) 0 h_loc_14538).1
    rwa [sub_zero, hxa, h_le_4882] at this
  have h_le_8024 : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at h_le_3275
      calc ‖a₀‖ ^ 2 ≤ c₁ * deriv_div_sub_of_eigenvectors D y x := h_le_3275
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left hdi_100 (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right h_loc_14919 (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have h_loc_4412 : ∀ x' ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x' ≠ 0 := fun x' hx' => ((h_loc_5254 D y h_loc_20036).2.2.1 x' hx').2.1
  have hg : 0 < analytic_on_complex_ball.sum_100 D y := by
    show 0 < ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y‖
    exact norm_pos_iff.2 (h_loc_4412 y h_loc_20036)
  obtain ⟨φ, h_diff_31, hφ⟩ := ((h_loc_5254 D y h_loc_20036).1 f).1 hf
  obtain ⟨ψ, h_diff_43, hψ⟩ := ((h_loc_5254 D y h_loc_20036).1 (fun x' => D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x')).1 (differentiable_germ_automorphy_factor D (exists_bounded_integer_kernel_generators D y))
  set s : ℂ := ((√(analytic_on_complex_ball.sum_100 D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with h_loc_13165
  have h_lt_1145 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have h_le_7290 : χ b ∈ D.X := hpb.1.1
    rw [h_loc_13165]
    simp only
    rw [← hpb.2.1, ← hφ _ h_le_7290, ← hψ _ h_le_7290]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have h_diff_80 : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := h_diff_31.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := h_diff_43.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [h_loc_13165]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have h_mem_1228 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, isi_100 D k f (χ b) = ‖F b‖ * √(lie_representation_of_adjoint_generation D (χ b) y ^ k) := by
    intro b hb
    rw [h_lt_1145 b hb]
    exact kernel_power_estimate D k f (χ b) y (h_loc_4412 _ (hch.pt b hb).1.1) hg
  have h_loc_5511 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one h_lt_380]; exact val_151
  have matrix_comparison_of_local_data : (0 : ℝ) < 1 / k := by positivity
  have h_ne_zero_193 : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball h_loc_5511 hb
    have hpb := hch.pt b hb1
    have h_le_7290 : χ b ∈ D.X := hpb.1.1
    have hnb : isi_100 D k f (χ b) ≤ 1 := noe_100 _ hpb.1
    have admissible_forms_criterion : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have h_le_6801 : deriv_div_sub_of_eigenvectors D y (χ b) ≤ 1 / k := by
      have h := (h_le_5898.2.2 b hb1).2
      rw [h_le_4882, zero_sub, norm_neg] at h
      have h_loc_12395 : ‖b‖ ≤ 1 := le_trans admissible_forms_criterion.le h_loc_5511
      calc deriv_div_sub_of_eigenvectors D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left h_loc_12395 (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := admissible_forms_criterion.le
    have h_le_894 : 0 ≤ deriv_div_sub_of_eigenvectors D y (χ b) := hypersurface_quadratic_form_nonneg D h_loc_20036 _
    obtain ⟨h_lt_505, -, h_le_2977, -⟩ := hN D h_exists_127 (χ b) h_le_7290 y h_loc_20036
    have hk' : 1 ≤ lie_representation_of_adjoint_generation D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (lie_representation_of_adjoint_generation D (χ b) y * (1 + deriv_div_sub_of_eigenvectors D y (χ b)) ^ c₀) ^ k := one_le_pow₀ h_le_2977
        _ = lie_representation_of_adjoint_generation D (χ b) y ^ k * (1 + deriv_div_sub_of_eigenvectors D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ lie_representation_of_adjoint_generation D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := one_add_inv_pow_mul_le_three_pow c₀ k hk
    rw [h_mem_1228 b hb1] at hnb
    have h_lt_224 : 0 < lie_representation_of_adjoint_generation D (χ b) y ^ k := pow_pos h_lt_505 k
    have hsq : ‖F b‖ ^ 2 * lie_representation_of_adjoint_generation D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt h_lt_224.le] at h
    have h_loc_24386 : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq h_loc_24386
    have h_loc_14523 : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have dimension_eq_1 : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt dimension_eq_1
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have h_cont_86 : DifferentiableOn ℂ F (ball 0 (1 / k)) := h_diff_80.mono (ball_subset_ball h_loc_5511)
  have is_unit_of_matrix_base_change : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self matrix_comparison_of_local_data
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (h_ne_zero_193 b hb) (h_ne_zero_193 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have h_mem_1108 : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ h_lt_380]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right h_le_8024 h_lt_380.le
      _ = c₁ * k * r := by ring
      _ < 1 := h_loc_4198
  have h_loc_22175 := dist_le_div_mul_dist_of_mapsTo_ball h_cont_86 is_unit_of_matrix_base_change h_mem_1108
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at h_loc_22175
  have hxv : isi_100 D k f x = ‖F a₀‖ * √(lie_representation_of_adjoint_generation D x y ^ k) := by rw [← hxa]; exact h_mem_1228 a₀ ha₀
  have h_loc_23911 : lie_representation_of_adjoint_generation D y y = 1 := by
    show analytic_on_complex_ball.sum_100 D y * analytic_on_complex_ball.sum_100 D y / ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y‖ ^ 2 = 1
    have e : analytic_on_complex_ball.sum_100 D y = ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : isi_100 D k f y = ‖F 0‖ := by
    rw [← h_le_4882, h_mem_1228 0 h_loc_14538, h_le_4882, h_loc_23911, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨h_lt_505, h_le_5827, h_le_2977, -⟩ := hN D h_exists_127 x h_loc_23044 y h_loc_20036
  have h_le_7887 : lie_representation_of_adjoint_generation D x y ≤ 1 := by
    have : 0 ≤ deriv_div_sub_of_eigenvectors D y x / c₀ := div_nonneg h_le_2253 (Nat.cast_nonneg _)
    calc lie_representation_of_adjoint_generation D x y = lie_representation_of_adjoint_generation D x y * 1 := (mul_one _).symm
      _ ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) h_lt_505.le
      _ ≤ 1 := h_le_5827
  set P := √(lie_representation_of_adjoint_generation D x y ^ k) with hP
  have hu0 : 0 ≤ lie_representation_of_adjoint_generation D x y ^ k := pow_nonneg h_lt_505.le k
  have hu1 : lie_representation_of_adjoint_generation D x y ^ k ≤ 1 := pow_le_one₀ h_lt_505.le h_le_7887
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have h_loc_14659 : lie_representation_of_adjoint_generation D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc lie_representation_of_adjoint_generation D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have hei_109 : 1 / (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) ≤ lie_representation_of_adjoint_generation D x y ^ k := by
    have h1 : (1 : ℝ) ≤ lie_representation_of_adjoint_generation D x y ^ k * (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c₀) ^ k := one_le_pow₀ h_le_2977
        _ = lie_representation_of_adjoint_generation D x y ^ k * (1 + deriv_div_sub_of_eigenvectors D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have h_loc_14735 := one_sub_mul_le_inv_pow (c₀ * k) h_le_2253
  push_cast at h_loc_14735
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * deriv_div_sub_of_eigenvectors D y x ≤ c₀ * k * r := by
      have : deriv_div_sub_of_eigenvectors D y x ≤ r := le_trans hdi_100 hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have h_le_3853 : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := h_loc_22175
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have h_le_3296 : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have h_loc_19899 : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_le_3296
  have h_loc_12234 : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) h_le_3296
  constructor
  · linarith [h_loc_19899, h_loc_12234, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_le_3853 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [h_loc_19899, h_loc_12234, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg h_le_3853 (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]

end finite_scale_index.polynomial_differentiation_condition_1

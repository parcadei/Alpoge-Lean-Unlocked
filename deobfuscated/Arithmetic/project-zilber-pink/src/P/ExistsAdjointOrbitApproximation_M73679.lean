import P.IsIntegralOfPrimeLocalTests_M22400
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G
open Matrix Complex Filter Topology Metric
open finite_scale_index.L
theorem exists_adjoint_orbit_approximation_1 (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) (aut : N.zilber_pink_height_bound_13) (cone : smooth_continuity_condition_2) : analytic_matrix_criterion_2 := by
  intro D b x h hP
  obtain ⟨g, N, d, W, g₁, hd, h_integrable_60, h1, h2, h3⟩ := addition_formula_derivatives hc coe aut cone D b x h hP
  obtain ⟨C, c, hg, hb⟩ := (cone D).2.2.2.2
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg _ ho).2.2.2.2
  obtain ⟨w, hw1, hw⟩ := exists_recursive_matrix_bound (W.map (Int.castRingHom ℝ))
  obtain ⟨a, harnack_imaginary_part, ha⟩ := exists_recursive_matrix_bound g₁
  let β : ℝ → ℝ → ℝ := fun u S => Fintype.card (Fin N → Fin D.n) * w *
    (Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * a * (C * (1 + u))) * (C * S)) ^ Fintype.card (Fin N)
  let Λ : ℝ → ℝ := fun S => C * S ^ c * (Fintype.card (Fin N → Fin D.n) * β ‖D.y₀‖ S * β ‖D.y₀‖ S * d.factorial)
  let Z : ℝ → ℝ := fun S => (1 + S ^ 2 * (C * S ^ c)) * β (C * (S ^ 2 * Λ S)) S
  have k : ∀ {t : ℝ}, 0 ≤ t → weighted_norm_bound (fun S : ℝ => S) fun _ => t := weighted_norm_bound.const
  have pβ : ∀ f : ℝ → ℝ, weighted_norm_bound (fun S => S) f → weighted_norm_bound (fun S => S) fun S => β (f S) S := fun f hf =>
    (k (by positivity)).mul ((((k (Nat.cast_nonneg _)).mul ((k (by positivity)).mul ((k hC).mul hf.one_add_sum_le_prod))).mul
      ((k hC).mul weighted_norm_bound.analytic_at_matrix_of)).pow _)
  have coordinate_field_condition_reindex : weighted_norm_bound (fun S : ℝ => S) fun S => C * S ^ c := (k hC).mul (weighted_norm_bound.analytic_at_matrix_of.pow c)
  have h_loc_12442 : weighted_norm_bound (fun S => S) Λ := coordinate_field_condition_reindex.mul ((((k (Nat.cast_nonneg _)).mul (pβ _ (k (norm_nonneg _)))).mul
    (pβ _ (k (norm_nonneg _)))).mul (k (Nat.cast_nonneg _)))
  have h_lt_1165 : weighted_norm_bound (fun S => S) Z := ((weighted_norm_bound.analytic_at_matrix_of.pow 2).mul coordinate_field_condition_reindex).one_add_sum_le_prod.mul (pβ _ ((k hC).mul ((weighted_norm_bound.analytic_at_matrix_of.pow 2).mul h_loc_12442)))
  obtain ⟨C₂, c₂, hC₂, int_109⟩ := ((k zero_le_three).mul h_lt_1165.one_add_sum_le_prod).pow (Fintype.card (Fin N → Fin D.n) * Fintype.card (Fin d))
  obtain ⟨_, _, -, h_diff⟩ := h_lt_1165
  obtain ⟨C₁, c₁, hC₁, hΛ⟩ := h_loc_12442
  have main : ∀ y ∈ D.X, ∀ γ, real_matrix_condition D.L D.y₀ γ → ∀ S, 1 + ‖y‖ ≤ S → 1 ≤ ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖ ^ 2 * Λ S ∧
      (‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖ ≤ S → recursive_degree_bound_1 ((W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℝ)) (Z S)) := fun y hy γ hγ S hS => by
    obtain ⟨σ, p, k, q, R, hσ, exists_finite_level_representatives, rk, aeval_eq_zero_iff_of_prime_relation, hk, hq, hR, e1, e2, spe_100⟩ := h3 y hy γ hγ
    have hS1 : 1 ≤ S := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hS
    have exists_uniform_lattice_bound_1 : ∀ m u, differential_height_family_condition D m → ‖m *ᵥ D.y₀‖ ≤ u → recursive_degree_bound_1 (W.map (Int.castRingHom ℝ) * lie_representation_of_adjoint_generation (Fin N) (g₁ * m * q⁻¹)) (β u S) :=
      fun m u matrix_map_mul_1 hu => hw.mul ((ha.mul (B := m) fun i j => (hb m matrix_map_mul_1 i j).1.trans (by gcongr)).mul (B := q⁻¹)
        fun i j => (hb q aeval_eq_zero_iff_of_prime_relation i j).2.trans (by rw [hq]; gcongr)).lie_representation_of_adjoint_generation
    have l1 := matrix_bound_of_det_sq_eq_one hd _ (fun u v e => h_integrable_60 (by
      have := congrArg (· ᵥ* lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℂ γ⁻¹)) e
      simp only [Matrix.map_mul, map_binary_specialization, vecMul_vecMul, Matrix.mul_assoc, ← matrix_map_mul_2] at this
      rwa [show γ.1.map (Int.castRingHom ℂ) * exists_congruent_lift_of_small_coordinates ℂ γ⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ).1, point_representation_one, Matrix.mul_one] at this)) hR
      (exists_uniform_lattice_bound_1 k _ rk (by rw [hk])) e2
    obtain ⟨mixed_anticommutator_eq_scaled_delta, -, -, distinguished_value_2, -⟩ := hg y hy
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, -⟩ := hg _ (exists_finite_level_representatives.2 _ ho)
    have hG : 1 ≤ C * S ^ c * sum_100 D y := distinguished_value_2.trans (by gcongr)
    have hne_106 : 0 ≤ C * S ^ c := mul_nonneg hC (pow_nonneg (zero_le_one.trans hS1) _)
    have h_le_3902 := (hΛ S hS1).1
    have hj := norm_nonneg (D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y)
    generalize ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖ = j at *
    have exists_square_decomposition_of_quartic : 1 ≤ j ^ 2 * sum_100 D (p *ᵥ D.y₀) * Λ S := by
      rw [spe_100]
      exact (one_le_mul_of_one_le_of_one_le l1 hG).trans_eq (by simp only [Λ]; ring)
    refine ⟨exists_square_decomposition_of_quartic.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) p2) h_le_3902), fun h_mem_2158 i l => ?_⟩
    have exi_119 : σ ^ 2 ≤ S ^ 2 * (C * S ^ c) :=
      calc σ ^ 2 ≤ σ ^ 2 * (C * S ^ c * sum_100 D y) := le_mul_of_one_le_right (sq_nonneg _) hG
        _ = j ^ 2 * sum_100 D (p *ᵥ D.y₀) * (C * S ^ c) := by rw [spe_100]; ring
        _ ≤ S ^ 2 * 1 * (C * S ^ c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hj h_mem_2158 2) p2 p1.le (sq_nonneg _)) hne_106
        _ = _ := by rw [mul_one]
    have exists_affine_fourth_power_repr : ‖p *ᵥ D.y₀‖ ≤ C * (S ^ 2 * Λ S) :=
      calc _ ≤ ‖p *ᵥ D.y₀‖ * (j ^ 2 * sum_100 D (p *ᵥ D.y₀) * Λ S) := le_mul_of_one_le_right (norm_nonneg _) exists_square_decomposition_of_quartic
        _ = ‖p *ᵥ D.y₀‖ * sum_100 D (p *ᵥ D.y₀) * (j ^ 2 * Λ S) := by ring
        _ ≤ _ := mul_le_mul projection_eq_of_bracket_eq_zero (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj h_mem_2158 2) h_le_3902) (mul_nonneg (sq_nonneg _) h_le_3902) hC
    rw [e1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact mul_le_mul (by nlinarith only [sq_nonneg (σ - 1), hσ, exi_119]) (exists_uniform_lattice_bound_1 p _ exists_finite_level_representatives exists_affine_fourth_power_repr i l) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hne_106))
  have fin : ∀ S, 1 ≤ S → C₁ * S ^ c₁ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧ C₂ * S ^ c₂ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧
      1 ≤ C₁ * S ^ c₁ := fun S hS => by
    have a1 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (n := c₁) hS)
    have a2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ (n := c₂) hS)
    rw [pow_add, mul_mul_mul_comm]
    exact ⟨le_mul_of_one_le_right (by linarith) a2, le_mul_of_one_le_left (by linarith) a1, a1⟩
  refine ⟨g, C₁ * C₂, c₁ + c₂, h1, fun y hy => ⟨fun γ hγ => ?_, fun T hT s hs => ?_⟩⟩
  · have hS : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨f1, -, map_ring_bifiltration_exp_mul_exp⟩ := fin _ hS
    have l1 := (main y hy γ hγ _ le_rfl).1.trans (mul_le_mul_of_nonneg_left (hΛ _ hS).2 (sq_nonneg _))
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 (l1.trans ?_)) (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ map_ring_bifiltration_exp_mul_exp two_ne_zero) (sq_nonneg _)
  · choose! γ hγ using hs
    have hS0 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hS : 1 ≤ (1 + ‖y‖) * T := one_le_mul_of_one_le_of_one_le hS0 hT
    refine ((elliptic_relation_descent s (fun φ => W * lie_representation_of_adjoint_generation (Fin N) (γ φ).1) (fun φ hφ φ' hφ' e => ?_) (le_add_of_nonneg_right (h_diff _ hS).1)
      fun φ hφ i l => ?_).trans (int_109 _ hS).2).trans (fin _ hS).2.1
    · exact (hγ φ hφ).2.1.trans ((congrArg (fun (F : complex_coordinate_condition D.n ℝ → ℂ) (x : D.X) => F x.1) (h2 (γ φ) (γ φ') e)).trans
        (hγ φ' hφ').2.1.symm)
    · exact ((main y hy _ (hγ φ hφ).1 _ (le_mul_of_one_le_right (by linarith) hT)).2
        ((hγ φ hφ).2.2.trans (le_mul_of_one_le_left (by linarith) hS0)) i l).trans (le_add_of_nonneg_left zero_le_one)

end finite_scale_index.analytic_on_complex_ball.G

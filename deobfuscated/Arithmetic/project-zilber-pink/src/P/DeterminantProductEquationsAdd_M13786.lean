import P.MulMemOfGapInduction_M68012

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition Filter Topology
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)

theorem determinant_product_equations_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem exists_int_of_ex_eq_one_1 {x : ℚ} (h : ex x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  rw [mul_comm] at hn
  exact ⟨n, by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hn⟩
theorem exists_integer_of_phase_translation {f : ℂ → ℂ} {ρ w : ℚ} {T : ℕ} (h : rational_growth_condition f ρ) (e : ∀ u ∈ matrix_point_compatibility, f u = ex w * f (u + T)) :
    ∃ n : ℤ, ρ * T + w = n := by
  obtain ⟨c, c0, hc⟩ := h
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have t : Tendsto (fun u : ℂ => u + T) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have := tendsto_nhds_unique (((hc.comp t).const_mul (ex (ρ * T + w : ℚ))).congr' (by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with u hu
    have a := ex_pow_succ_ne_zero (ρ * u)
    have b := ex_pow_succ_ne_zero (ρ * T)
    rw [e u hu, Function.comp, mul_add]
    push_cast
    rw [determinant_product_equations_add, determinant_product_equations_add]
    field_simp)) hc
  exact exists_int_of_ex_eq_one_1 ((mul_eq_right₀ c0).1 this)
theorem regular_away_from_pole_criterion {l : ℕ} (lp : l.Prime) (exists_square_decomposition_of_quartic : ¬ l ∣ 2) {X : upper_half_plane_relation g ℤ} (s : Isr_100 l (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X))
    (h : ∀ a, (l : ℤ) ∣ map_aeval_eq_zero_of_ker_le (X *ᵥ a) a) : Isr_100 l X := by
  have ope_100 : ∀ a b, (l : ℤ) ∣ map_aeval_eq_zero_of_ker_le (X *ᵥ a) b - map_aeval_eq_zero_of_ker_le (X *ᵥ b) a := fun a b => by
    have : map_aeval_eq_zero_of_ker_le (X *ᵥ a) b - map_aeval_eq_zero_of_ker_le (X *ᵥ b) a = a ⬝ᵥ (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X) *ᵥ b := by
      rw [ArithmeticMatrixTheory.linearized_chart_skew a, sub_neg_eq_add, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Xᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  intro i j
  have := ArithmeticMatrixTheory.dvd_coeff_of_dvd_chart (l := l) (d := X *ᵥ Pi.single j 1) (fun n => by
    have k := dvd_add (dvd_sub (dvd_sub (h (Pi.single j 1 + n)) (h n)) (h (Pi.single j 1))) (ope_100 (Pi.single j 1) n)
    rw [ArithmeticMatrixTheory.linearized_chart_skew, dvd_neg]
    refine ((Nat.prime_iff_prime_int.1 lp).dvd_or_dvd (a := 2) ?_).resolve_left fun e => exists_square_decomposition_of_quartic (by exact_mod_cast e)
    convert k using 1
    simp only [mulVec_add, ArithmeticMatrixTheory.chart_pairing_add_left, ArithmeticMatrixTheory.linearized_chart_add_right]
    ring) i
  simpa using this

theorem prime_condition_of_valuation (ac : complex_tuple_arithmetic_condition) (sys : valuative_matrix_condition_2) : intermediate_valuation_condition_50 := by
  intro g M lv c₀ τ z R e l s₀ N s lp lt e0 hR integer_ring_criterion_of_saturation sq sk hu az integral_exponent_matrix h
  obtain ⟨𝒯, ⟨M0, ⟨q, hq⟩, -⟩, -⟩ := lv.2.1
  have analytic_at_of_local_condition := lp.pos
  have exists_uniform_length_of_degree_growth : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
  have exists_square_decomposition_of_quartic : ¬ l ∣ 2 := fun e => exists_uniform_length_of_degree_growth (e.trans ⟨2 * q, by omega⟩)
  have mem_span_bounded_kernel_vectors := Nat.prime_iff_prime_int.1 lp
  obtain ⟨-, κ, hκ⟩ := ac g M lv c₀ R hR integer_ring_criterion_of_saturation
  obtain ⟨m, hm⟩ := exists_integer_of_phase_translation (w := 0) az fun u a => by rw [(hu u a).2.2.2, ← Int.cast_zero, Rat.cast_intCast, quadratic_exp_invariant_int_shift, one_mul]
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq sk ⊢
  have up : ∀ n : ℕ, ∀ u ∈ matrix_point_compatibility, u + n ∈ matrix_point_compatibility := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ matrix_point_compatibility, bounded_doubled_coordinates l c₀ (τ u) x =
      (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * bounded_doubled_coordinates l c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨evr_100, blm_100, def_100, -⟩ := hu _ (up (n * e) u a)
      rw [ih, ((hκ _ evr_100 blm_100).2.2 l analytic_at_of_local_condition).1, ← def_100, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have map_zeta_ratio_inv_action : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (ex_one_div_is_primitive_root (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨-2 * m, regular_away_from_pole_criterion lp exists_square_decomposition_of_quartic (fun i j => ?_) fun a => ?_⟩
  · rw [show (s • ν - (-2 * m) • N)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (s • ν - (-2 * m) • N) =
      s • (νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν) + (2 * m) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) by
        simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
      show νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν = 0 from sk, smul_zero, zero_add]
    exact (integral_exponent_matrix i j).mul_left _
  obtain ⟨η, D, k, ρ, padic_field_derivation, h_arg_7714, e1, b, t, ht, e2⟩ := h a
  generalize hx : (4 : ℤ) • a + (2 * l : ℤ) • η = x at h_arg_7714
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast analytic_at_of_local_condition.ne'
  obtain ⟨c, hc⟩ := exists_integer_of_phase_translation (w := (4 * q ^ 2 * map_aeval_eq_zero_of_ker_le (ν *ᵥ x) x : ℤ) / l) (T := 8 * M ^ 2 * l * e) h_arg_7714 fun u a => by
    obtain ⟨evr_100, blm_100, -⟩ := hu _ (up (8 * M ^ 2 * l * e) u a)
    rw [it (8 * M ^ 2 * l) x u a, pow_right_comm, pow_mul, map_zeta_ratio_inv_action, one_pow, one_pow, one_mul,
      show ((8 * M ^ 2 * l : ℕ) : ℤ) • ν *ᵥ x = (4 * (2 * l) : ℤ) • ((M : ℤ) ^ 2) • ν *ᵥ x by push_cast; module,
      ArithmeticMatrixTheory.theta_pair_lattice_translation (doubled_coordinates_vanish sys analytic_at_of_local_condition evr_100 blm_100).1, ArithmeticMatrixTheory.linearized_chart_zsmul_left, not_mem_of_residue_relations]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have spe_100 : 8 * M ^ 2 * m * l ^ 2 * k = D * (l * c - 4 * q ^ 2 * map_aeval_eq_zero_of_ker_le (ν *ᵥ x) x) := by
    have l1 : (l : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * l ^ 2 * e * e1 - 8 * M ^ 2 * l ^ 2 * k * hm
  have finite_prime_condition_of_max_valuation_diff : t * s * (l * c - 4 * q ^ 2 * map_aeval_eq_zero_of_ker_le (ν *ᵥ x) x) = 8 * M ^ 2 * m * (t * map_aeval_eq_zero_of_ker_le (N *ᵥ a) a + l * b) :=
    mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity) (by linear_combination 8 * M ^ 2 * m * e2 - t * s * spe_100)
  have integral_polynomial_hypothesis_of_aux_conditions : (l : ℤ) ∣ t * ((2 * M) ^ 2 * map_aeval_eq_zero_of_ker_le ((s • ν - (-2 * m) • N) *ᵥ a) a) := by
    refine ⟨t * s * c - 8 * M ^ 2 * m * b - t * s * 4 * q ^ 2 *
      (8 * map_aeval_eq_zero_of_ker_le (ν *ᵥ a) η + 8 * map_aeval_eq_zero_of_ker_le (ν *ᵥ η) a + 4 * l * map_aeval_eq_zero_of_ker_le (ν *ᵥ η) η), ?_⟩
    rw [← hx] at finite_prime_condition_of_max_valuation_diff
    simp only [sub_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ArithmeticMatrixTheory.chart_pairing_add_left, ArithmeticMatrixTheory.linearized_chart_add_right, ArithmeticMatrixTheory.linearized_chart_zsmul_left, ArithmeticMatrixTheory.chart_pairing_zsmul_right,
      ArithmeticMatrixTheory.linearized_chart_sub_left, hq] at finite_prime_condition_of_max_valuation_diff ⊢
    push_cast at finite_prime_condition_of_max_valuation_diff ⊢
    linear_combination -finite_prime_condition_of_max_valuation_diff
  exact (mem_span_bounded_kernel_vectors.dvd_or_dvd ((mem_span_bounded_kernel_vectors.dvd_or_dvd integral_polynomial_hypothesis_of_aux_conditions).resolve_left ht)).resolve_left fun d =>
    lp.not_dvd_mul exists_square_decomposition_of_quartic exists_uniform_length_of_degree_growth (by exact_mod_cast mem_span_bounded_kernel_vectors.dvd_of_dvd_pow d)

end SiegelGeometry.MatrixSpecialization

import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.PadicComplexValuation_M14512
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6
open finite_scale_index finite_scale_index.lie_matrix_subgroup.Int_100 Matrix Metric
variable {D : IsHypersurfacePresentation} {x y : complex_coordinate_condition D.n ℝ} {R : ℕ}

theorem isi_100 (s : projective_point_field_condition D.L R) (r : 3 ≤ R) (hy : y ∈ D.X) (hx : x ∈ D.X) (b : ‖y‖ ≤ R) {κ : ℝ} (shifted_commutator_sandwich_eq_zero : 1 ≤ κ) (e : H.Eqv D κ y x) :
    ‖x‖ ≤ κ * R ^ (10 * R + 15) := by
  have add_le_mul_add_div : (3 : ℝ) ≤ R := by exact_mod_cast r
  have r1 : (1 : ℝ) ≤ R := by linarith
  have dl : ∀ {u v : complex_coordinate_condition D.n ℝ} {a b : ℕ}, (∀ i, |u i| ≤ R ^ a) → (∀ i, |v i| ≤ R ^ b) → |u ⬝ᵥ v| ≤ R ^ (a + b + 1) := fun h h' =>
    (abs_dot_product_le_1 h h').trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 s.1) (by positivity)).trans_eq (by ring))
  have c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R ^ 1 := fun i j k => by rw [pow_one]; exact_mod_cast s.2 i j k
  have mixed_anticommutator_eq_scaled_delta : ∀ i, |y i| ≤ R ^ 1 := fun i => (norm_le_pi_norm y i).trans (b.trans_eq (pow_one _).symm)
  have a1 : ∀ i j, |ad D.L ℝ y i j| ≤ R ^ 3 := fun i j => by
    simpa [ad, Matrix.sum_apply, dotProduct] using dl mixed_anticommutator_eq_scaled_delta fun l => c l i j
  have a2 : ∀ i j, |scaled_mul_mem_filtration D.L ℝ i j| ≤ R ^ 4 := fun i j => by
    simpa [scaled_mul_mem_filtration, trace, Matrix.mul_apply, dotProduct] using dl (u := 1) (a := 0) (fun _ => by simp) fun p => dl (c i p) fun l => c j l p
  have a3 : ∀ i j, |L.affine_map_intertwines D.L y i j| ≤ R ^ 8 := fun i j => by
    have h1 : |(ad D.L ℝ y ^ 2) i j| ≤ R ^ 7 := sq (ad D.L ℝ y) ▸ dl (a1 i) fun l => a1 l j
    have h2 : |(1 : transform_compatible D.n ℝ) i j| ≤ R ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ r1)
    refine (abs_add_le ((1 : transform_compatible D.n ℝ) i j) (2 * (ad D.L ℝ y ^ 2) i j)).trans ?_
    rw [abs_mul, abs_two, pow_succ (R : ℝ) 7]
    nlinarith [(abs_nonneg _).trans h1]
  have q : ∀ {u : complex_coordinate_condition D.n ℝ} {a : ℕ}, a ≤ 5 * R → (∀ i, |u i| ≤ R ^ a) → u ⬝ᵥ D.exists_exponential_summability y *ᵥ u ≤ R ^ (10 * R + 15) := fun l h =>
    (le_abs_self _).trans ((dl h fun i => dl (fun j => (abs_neg _).trans_le (dl (a2 i) fun l => a3 l j)) h).trans
      (pow_le_pow_right₀ r1 (by omega)))
  have le_one_sub_inv_mul : ∀ i j, |(scaled_mul_mem_filtration D.L ℝ).adjugate i j| ≤ R ^ (5 * R) := fun i j => by
    rw [adjugate_apply]
    refine (det_le (abv := AbsoluteValue.abs) (x := (R : ℝ) ^ 4) fun k l => ?_).trans ?_
    · rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [abs_one.trans_le (one_le_pow₀ r1), abs_zero.trans_le (by positivity), a2 k l]
    · rw [Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
      exact (mul_le_mul ((Nat.cast_le.2 ((Nat.factorial_le s.1).trans R.factorial_le_pow)).trans_eq (Nat.cast_pow _ _))
        (pow_le_pow_right₀ r1 (Nat.mul_le_mul_left 4 s.1)) (by positivity) (by positivity)).trans_eq (by ring)
  have iterate_two_pow_le_ack : 1 ≤ |(scaled_mul_mem_filtration D.L ℝ).det| := by
    have n := L.killing_det_ne_zero (R := ℝ) D.mem
    rw [show (scaled_mul_mem_filtration D.L ℝ).det = ((scaled_mul_mem_filtration D.L ℤ).det : ℤ) from ((Int.castRingHom ℝ).map_det _).symm] at n ⊢
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n)
  have q0 : ∀ z ∈ D.X, z ⬝ᵥ D.exists_exponential_summability z *ᵥ z = D.y₀ ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ D.y₀ := fun z u => by
    obtain ⟨a, h, rfl⟩ := trdeg_of_independent_coordinate_polynomials u
    rw [quadratic_form_change_basis h.1, (inv_mul_vec_mul_vec_and_converse h.1 _).1]
  have bracket_quadratic_form_le := (e x).2.trans (mul_le_mul_of_nonneg_left (((q0 x hx).trans (q0 y hy).symm).trans_le (q (by omega) mixed_anticommutator_eq_scaled_delta)) (by linarith))
  have e1 : D.exists_exponential_summability y *ᵥ L.affine_map_intertwines D.L y *ᵥ x = -(scaled_mul_mem_filtration D.L ℝ *ᵥ x) := by
    rw [mulVec_mulVec, show D.exists_exponential_summability y = -(_ * L.affine_map_intertwines D.L y) from rfl, neg_mul, mul_assoc, L.intertwiner_mul_self (L.mem_homogeneous_system_1 hy).1, mul_one, neg_mulVec]
  have e2 : x ⬝ᵥ D.exists_exponential_summability y *ᵥ x = -((L.affine_map_intertwines D.L y *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x) := by
    rw [L.scaled_pairing_comm, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_mul_of_one_le_left (abs_nonneg _) iterate_two_pow_le_ack).trans ?_
  have spe_100 : (scaled_mul_mem_filtration D.L ℝ).det * x i = (scaled_mul_mem_filtration D.L ℝ).adjugate i ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x :=
    congrFun (show (scaled_mul_mem_filtration D.L ℝ).det • x = (scaled_mul_mem_filtration D.L ℝ).adjugate *ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]) i
  have definable_formula_exists_arrays := q le_rfl (le_one_sub_inv_mul i)
  rw [← abs_mul, spe_100]
  generalize (scaled_mul_mem_filtration D.L ℝ).adjugate i = u at definable_formula_exists_arrays
  generalize L.affine_map_intertwines D.L y *ᵥ x = w at e1 e2
  have finite_prime_condition_of_max_valuation_diff : w ⬝ᵥ D.exists_exponential_summability y *ᵥ u = u ⬝ᵥ D.exists_exponential_summability y *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y from (deriv_eval_eq_sum_linear_coeff_mul_deriv hy).1, dotProduct_comm]
  have p1 := dot_mul_vec_nonneg_of_mem hy (u + w)
  have p2 := dot_mul_vec_nonneg_of_mem hy (u - w)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, finite_prime_condition_of_max_valuation_diff, e1, dotProduct_neg] at p1 p2
  have := le_mul_of_one_le_left (show (0 : ℝ) ≤ R ^ (10 * R + 15) by positivity) shifted_commutator_sandwich_eq_zero
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem exists_exponential_counting_parameters (r : 4 ≤ R) : (2 ^ R * 2 ^ R) ^ (R + 1) * R ^ (10 * R + 15) ≤ A 1 R := by
  have h : R ^ 2 ≤ 2 ^ R := Nat.le_induction le_rfl (fun n l h => by rw [pow_succ 2]; nlinarith) R r
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans (le_trans ?_ (N.exi_138 R))
  rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by rw [pow_add]; nlinarith)
theorem exists_rescaled_parameter_bounds (G : TranslatedThresholdFamily D R) {β : ℂ → complex_coordinate_condition D.n ℝ} {z t t' : ℂ} {ρ : ℝ} (p : 0 < ρ) (m : Set.MapsTo β (ball z ρ) D.X)
    (a : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z ρ)) (h : ‖t - z‖ ≤ ρ / 2) (h' : ‖t' - z‖ ≤ ρ / 2) :
    H.Eqv D (2 ^ R * 2 ^ R) (β t) (β t') :=
  have k : ∀ t, ‖t - z‖ ≤ ρ / 2 → H.Eqv D (2 ^ R) (β z) (β t) := fun t h =>
    have u := mem_ball_iff_norm.2 (h.trans_lt (half_lt_self p))
    eqv_mono (m (mem_ball_self p)) (m u) (pow_le_pow_left₀ (div_nonneg p.le (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith)) R)
      (G.exists_scalar_matrix β z ρ m a t u)
  equiv_trans_1 (by positivity) (by positivity) (is_symm_smul_single_zero (k t h)) (k t' h')
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6

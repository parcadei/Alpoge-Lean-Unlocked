import P.DistLeOfRareResidueError_M17614

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.recursive_degree_bound_1
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def exists_combined_theta_data (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def Con_100 (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem controlled_morphism_pos : 0 < Con_100 R z := Real.exp_pos _
theorem theta_height_nonneg (c : z ∈ U a) : 0 ≤ exists_combined_theta_data z := sum_nonneg fun j _ => by linarith [c j]
theorem exp_theta_height_le (b : ContainsSpecialLinear_1 R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * exists_combined_theta_data z) * Real.exp (2 * exists_combined_theta_data z) * Real.exp (2 * exists_combined_theta_data z) ≤ X * Con_100 R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = exists_combined_theta_data z - a := by simp [exists_combined_theta_data, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y controlled_morphism_pos.le)
  rw [Con_100, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := theta_height_nonneg c
  have p2 : 3 * (R * exists_combined_theta_data z) ≤ π * (R * exists_combined_theta_data z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem norm_prod_inv_pow : ‖∏ j, (eval_product_coeff_relation z j)⁻¹ ^ R‖ = Con_100 R z := by
  simp only [norm_prod, norm_pow, eval_product_coeff_relation, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, Con_100, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem prod_pow_mul_inv_pow : (∏ j, eval_product_coeff_relation z j ^ R) * ∏ j, (eval_product_coeff_relation z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, eval_product_coeff_relation, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem eval_add_single_one (j : Fin a) : eval_product_coeff_relation (z + Pi.single j 1) = eval_product_coeff_relation z := funext fun l => by
  rw [eval_product_coeff_relation, eval_product_coeff_relation, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem exists_coordinate_slice_degree_lt_three {n : ℕ} {Θ : V a → InvolutionPreservingRepresentation n} {N : Fin a → InvolutionPreservingRepresentation n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = determinant_product_equations (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ height_estimate_of_quartic_duplication (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = determinant_product_equations (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← frobenius_scaling_estimate, zero_add]
  simp only [height_estimate_of_quartic_duplication, this, determinant_product_equations, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem term_eq_of_weight_eq : wt (2 * R) ∅ z = Con_100 R z * Con_100 R z := by rw [Con_100, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem inverse_power_approximation_bound {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, eval_product_coeff_relation z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (eval_product_coeff_relation z j)⁻¹ ^ R - u‖ ≤ δ * Con_100 R z := by
  rw [← norm_prod_inv_pow, ← one_mul u, ← prod_pow_mul_inv_pow (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (delta_le_initial_mul_pow_two : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have frame_residual : (2 : ℝ) ≤ X := by exact_mod_cast x
  have h_le_4472 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have distinguished_value_2 : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast delta_le_initial_mul_pow_two
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 distinguished_value_2

theorem exists_uniform_lattice_bound_1 (one : number_field_mv_polynomial_condition) (level_presentation_criterion : polynomial_coefficient_condition_5) : theta_stabilizer_action_norm_bound := by
  intro R a n q m f G G' T b M mul_le_small_rpow auxiliary_polynomial_substitution_1 co
  obtain ⟨p, dp, chart_linear_comp_eq_transition, mul_vec_mem_valuation_ring⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩ := exists_exponential_counting_parameters b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have representation_comp_vars : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, abv_100⟩ := exists_aeval_compatible_specialization b hn (N := fun j => T j - 1) (fun j => ⟨(M.exists_universal_support_polynomial j).1, fun l =>
    (((M.exists_universal_support_polynomial j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.exists_universal_support_polynomial j).2.2 i k, bounded_one i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 abv_100
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, determinant_product_equations]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → has_normalized_inverse_data (X * Real.exp (2 * exists_combined_theta_data z)) (Θ w) := fun z c y w e =>
    (abv_100 w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast deformed_anticommutator) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * exists_combined_theta_data z) := fun z c => Real.one_le_exp (by linarith [theta_height_nonneg c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.eve_101 z c).2 j).2]
  have bracket_eq_zero_of_fixed : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have combine_algebra_blocks : ∀ z ∈ U a, has_normalized_inverse_data (X ^ 4 * Con_100 R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := dist_le_of_rare_residue_error (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show Con_100 R z = Con_100 R w by simp only [Con_100, e]]
    refine (has_normalized_inverse_data.mul (c := R * Real.exp (R * exists_combined_theta_data w)) (fun k i => (M.transfer_invariant_valuation_predicate w u y i k).2) (tb w u (bracket_eq_zero_of_fixed y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * exists_combined_theta_data w) * Real.exp (2 * exists_combined_theta_data w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * exists_combined_theta_data w) * Real.exp (2 * exists_combined_theta_data w) * Real.exp (2 * exists_combined_theta_data w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * Con_100 R w) := mul_le_mul_of_nonneg_left (exp_theta_height_le b ha cubic_parameter_bound u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → has_normalized_inverse_data (X ^ 6 * Con_100 R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := dist_le_of_rare_residue_error (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.eve_101 z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : exists_combined_theta_data w = exists_combined_theta_data z := by simp only [exists_combined_theta_data, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (bracket_eq_zero_of_fixed y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * exists_combined_theta_data w)) (fun i k => (M.transfer_invariant_valuation_predicate w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * exists_combined_theta_data z) * Real.exp (2 * exists_combined_theta_data z) * Real.exp (2 * exists_combined_theta_data z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * Con_100 R z) := mul_le_mul (by gcongr) (exp_theta_height_le b ha cubic_parameter_bound c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, eval_product_coeff_relation z j ^ R) z := (PadicComplexValuation.witt_filtration_finset_prod univ fun j _ => (co j).2.1.pow R).ana_103 is_open_weighted_columns mul_le_small_rpow.1
  choose P bounded_bilinear_relation_complexity component_mul_projection_apply using fun (t : Fin q) (k : Fin n) => level_presentation_criterion a L (fun z => (∏ j, eval_product_coeff_relation z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (analytic_at_matrix_mul_entry (fun k i => (M.ana_103 i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (controlled_morphism_pos (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← norm_prod_inv_pow]
      rw [← norm_mul, prod_pow_mul_inv_pow, norm_one, one_mul]; exact combine_algebra_blocks z c t k, fun j => by simp only [eval_add_single_one, mp z c]⟩
  obtain ⟨B, hB, subgroup_coefficient_ring⟩ : ∃ B : V a → analytic_polynomial_indices q n, (∀ z t k, B z t k = MvPolynomial.eval (eval_product_coeff_relation z) (P t k) * ∏ j, (eval_product_coeff_relation z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (eval_product_coeff_relation z) (P t k) * ∏ j, (eval_product_coeff_relation z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [eval_add_single_one]⟩
  have pB : ∀ t k, PadicComplexValuation (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((PadicComplexValuation.flat_step_of_bounded_projectors (bounded_bilinear_relation_complexity t k) fun j => (co j).2.1).mul ((PadicComplexValuation.witt_filtration_finset_prod univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.ana_103 i k).1
  have adjoin_image_eq_top_of_base_change : ∀ k, GeneralPosition_1 f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [subgroup_coefficient_ring, hp, ((M.eve_101 z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, PositiveTraceInvolution (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((adjoin_image_eq_top_of_base_change k).ana_103 ga mul_le_small_rpow i z c).sub (h4 z i k), fun j _ z c ξ x => (evaluate_coordinate_update_matrix (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.exists_universal_support_polynomial j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := mem_open_of_mem_minor c
    have y := controlled_morphism_pos (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * Con_100 R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact inverse_power_approximation_bound (component_mul_projection_apply t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.eve_101 z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right representation_comp_vars (by positivity)).trans_eq ?_)
    rw [term_eq_of_weight_eq]; ring
  choose v exists_uniform_exponent_for_matrix_coefficients exists_uniform_adjoint_residual_bound using fun k => prime_specialization_of_uniformizer ga mul_le_small_rpow auxiliary_polynomial_substitution_1 (κ := exists_ring_maps_with_nilpotent_images 3 (3 + 2 * R + 9)) (fun g B mixed_anticommutator_eq_scaled_delta y2 h_le_4472 => mul_vec_mem_valuation_ring g B mixed_anticommutator_eq_scaled_delta y2 fun z x y => h_le_4472 z x (y.trans (by norm_num)))
    dp chart_linear_comp_eq_transition (fun j => (co j).1) (adjoin_image_eq_top_of_base_change k) (exists_coordinate_slice_degree_lt_three h1 h2 k) (i0 k) univ
  choose A is_term_of_coordinate_selection eA using exists_uniform_exponent_for_matrix_coefficients
  rw [card_univ, Fintype.card_fin] at is_term_of_coordinate_selection exists_uniform_adjoint_residual_bound
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (is_term_of_coordinate_selection k t).mono differential_criterion_of_chordal_bounds, fun z c i k => ?_⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((exists_uniform_adjoint_residual_bound k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : InvolutionPreservingRepresentation n) i k - (1 : InvolutionPreservingRepresentation n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 delta_le_initial_mul_pow_two
  refine ⟨shifted_commutator_sandwich_eq_zero.trans w, fun j => le_trans (le_of_eq ?_) ((mul_106 j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [IsRelativeDerivation_1, fderiv_sub_const]

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.recursive_degree_bound_1

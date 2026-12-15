import P.EvenHeightInequalities_M73985
import P.ExistsMaximalIdealOfValuation_M37331
import P.ContDiffAtSmulFderivApply_M81986
import P.DetMonoOfPosSemidefSub_M79382

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound.FiniteMatrixFamilies_2
open Matrix Complex Metric finite_scale_index finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.SeparatingCoordinateFamily
variable {n j : ℕ} {L : IntegralLieBracket n} {x y b : complex_coordinate_condition n ℝ} {N : Seminorm ℝ (complex_coordinate_condition n ℝ)} (m : NormalizedWeightCoordinates L y N) (h : y ∈ homogeneous_system_of_integral_extension L)
include m h
theorem affine_product_remainder_le (k : b ∈ block_diagonal_adjoint L y) {r : ℝ} (l : N (normalized_coordinate_ratio L y b - y) ≤ r) (l' : N b ≤ r) {u : complex_coordinate_condition n ℝ} (o : N u ≤ 1) :
    N ((affine_map_intertwines L y * affine_map_intertwines L (normalized_coordinate_ratio L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have mul_le_small_rpow : ∀ w, N (affine_map_intertwines L y *ᵥ w) ≤ N w := fun w => le_of_sq_le_sq_4 (by rw [m.sq, m.sq, quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq, hom_200 h, scaled_pairing_comm])
  have e := eq_add_of_sub_eq (ad_mul_vec_normalized_sub k)
  obtain ⟨d, hd⟩ : ∃ d, normalized_coordinate_ratio L y b = y + d := ⟨normalized_coordinate_ratio L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have tendsto_inv_pow_at_top_zero := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.exists_integral_commutator_expansion b d).trans ((mul_le_mul l' l (apply_nonneg N d) tendsto_inv_pow_at_top_zero).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, ad_add_3, ad_smul_of_comm_ring, ad_mul_vec_eq_commutator, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have ana_103 := congrArg (· *ᵥ u) (k.1.dist_le_of_approximates_linear h)
  have e1 : affine_map_intertwines L (y + d) *ᵥ u = affine_map_intertwines L y *ᵥ u - (4 : ℝ) • affine_map_intertwines L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [affine_map_intertwines, ad_add_3, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at ana_103 h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • ana_103
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, hom_200 h, hom_200 h, show ∀ a b c : complex_coordinate_condition n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (mul_le_small_rpow _).trans ?_
  have p : ∀ {v w : complex_coordinate_condition n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.exists_integral_commutator_expansion _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem extended_imaginary_part_bound (hx : x ∈ homogeneous_system_of_integral_extension L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • finite_type_of_open_fiber_point L y - finite_type_of_open_fiber_point L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((fiber_matrix_pos_def h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (fiber_matrix_pos_def hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.power_series_map_of_derivations x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem affine_product_norm_lower_bound (inv_height_bound_iff_mul_mem : quadratic_form_product_lower_bound) (hx : x ∈ homogeneous_system_of_integral_extension L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : complex_coordinate_condition j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((affine_map_intertwines L y * affine_map_intertwines L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point L y) B ^ 2 ≤ g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point L x) B * g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point L (affine_map_intertwines L y *ᵥ x)) B := by
  have i : (affine_map_intertwines L y * affine_map_intertwines L x)⁻¹ = affine_map_intertwines L x * affine_map_intertwines L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (affine_map_intertwines L x), intertwiner_mul_self hx.1, one_mul, intertwiner_mul_self h.1])
  have a : finite_type_of_open_fiber_point L y * (affine_map_intertwines L y * affine_map_intertwines L x) = finite_type_of_open_fiber_point L x := by rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, neg_mul, mul_assoc, ← mul_assoc (affine_map_intertwines L y), intertwiner_mul_self h.1, one_mul]
  have a' : finite_type_of_open_fiber_point L y * (affine_map_intertwines L x * affine_map_intertwines L y) = finite_type_of_open_fiber_point L (affine_map_intertwines L y *ᵥ x) := by
    rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, (parabolic_lie_automorphism_affine h.1).affine_map_intertwines (intertwiner_mul_self h.1), neg_mul, mul_assoc, mul_assoc]
  have := inv_height_bound_iff_mul_mem n j (finite_type_of_open_fiber_point L y) (affine_map_intertwines L y * affine_map_intertwines L x) B 16 δ u (fiber_matrix_pos_def h) (a ▸ fiber_matrix_pos_def hx) r (by norm_num) (a ▸ extended_imaginary_part_bound m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem exi_138 {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem exists_maximal_ideal_of_valuation : analytic_continuity_of_continuation_and_residues := fun _ inv_height_bound_iff_mul_mem D t P R c d β χ not_countable_image_ball hI id ir nat_matrix_to_real hypersurface_presentation_inr ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := exists_normalized_weight_coordinates h
  have e : ∀ v, quadratic_forms_eq_sum_embeddings D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have finite_complex_tuple_condition : (8192 : ℝ) ≤ R := by exact_mod_cast not_countable_image_ball.1
  replace nat_matrix_to_real : (c : ℝ) ≤ R := Nat.cast_le.2 nat_matrix_to_real
  replace hypersurface_presentation_inr : (d : ℝ) ≤ R := Nat.cast_le.2 hypersurface_presentation_inr
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 not_countable_image_ball.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir finite_complex_tuple_condition nat_matrix_to_real hypersurface_presentation_inr nR
  have definable_vector_combination := exi_138 finite_complex_tuple_condition
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) tendsto_inv_pow_at_top_zero]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right finite_complex_tuple_condition (by positivity)
  have add_le_mul_add_div : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right finite_complex_tuple_condition tendsto_inv_pow_at_top_zero.le
  have exists_finite_level_representatives : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ tendsto_inv_pow_at_top_zero.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] complex_coordinate_condition D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ block_diagonal_adjoint D.L D.y₀ ∧ χ a = normalized_coordinate_ratio D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (map_mem_valuation_subring_iff h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, normalized_pairing_eq h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (real_part_pairing_eq_1 _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.exists_theta_mem_mul_with_smul_identity.1, deriv_div_sub_of_eigenvectors, e, zero_sub, norm_neg] at u w
    have w' := le_of_sq_le_sq_4 w
    refine ⟨k, f.symm, w', le_of_sq_le_sq_4 (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (normalized_coordinate_ratio D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (ad_mul_vec_normalized_sub k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.exists_integral_commutator_expansion (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul nat_matrix_to_real (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have bracket_quadratic_form_le : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have definable_formula_exists_arrays : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (exists_finite_level_representatives 6) (by norm_num)) q0 (by nlinarith)
  have eva_104 : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (exists_finite_level_representatives 6)).trans bracket_quadratic_form_le)
  have definable_exists_finite_coefficient_data : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right definable_vector_combination (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, tendsto_inv_pow_at_top_zero, by linarith, definable_exists_finite_coefficient_data.trans (mul_le_mul_of_nonneg_left definable_formula_exists_arrays (le_trans (by positivity) definable_vector_combination)), eva_104, definable_exists_finite_coefficient_data, definable_formula_exists_arrays.trans eva_104,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have base_bound_of_witness := fun a o => mem_homogeneous_system_1 (ch.pt a o).1.1
  have symmetric_shear_conjugation : 0 < g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point D.L D.y₀) B := (E.pos_def_congruence_of_full_rank (fiber_matrix_pos_def h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point D.L (χ a)) B / g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point D.L D.y₀) B := fun a o =>
    div_pos (E.pos_def_congruence_of_full_rank (fiber_matrix_pos_def (base_bound_of_witness a o)) rk).det_pos symmetric_shear_conjugation
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have polynomial_family_relation_of_det_bound : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point D.L (χ a)) B / g_of_lefschetz_and_symmetric_operators (finite_type_of_open_fiber_point D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((affine_map_intertwines D.L D.y₀ * affine_map_intertwines D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (polynomial_family_relation_of_det_bound a o)).ne').symm, div_mul_div_comm, ← sq, ch.adj_100 a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (affine_product_norm_lower_bound m h inv_height_bound_iff_mul_mem (base_bound_of_witness a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ symmetric_shear_conjugation).2 (det_estimate_le_pow_mul (fiber_matrix_pos_def (base_bound_of_witness a o)) (extended_imaginary_part_bound m h (base_bound_of_witness a o) (l1 a o)) B (mul_vec_injective_of_full_column_rank B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left tendsto_inv_pow_at_top_zero.le (exists_finite_level_representatives 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (polynomial_family_relation_of_det_bound _ a)], up _ a⟩) (abs_nonneg _) tendsto_inv_pow_at_top_zero.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have cont_diff_at_smul_fderiv_apply : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, nonproportional_of_distinct_unit_residues⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, quadratic_form_change_of_basis, iso, zero_mulVec, dotProduct_zero]⟩)
    have exists_uniform_valuation_bound_of_is_algebraic : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace nonproportional_of_distinct_unit_residues := fun z => nonproportional_of_distinct_unit_residues _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 nonproportional_of_distinct_unit_residues
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 nonproportional_of_distinct_unit_residues exists_uniform_valuation_bound_of_is_algebraic
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := le_of_sq_le_sq_4 (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := le_of_sq_le_sq_4 (v1.trans_eq (one_pow 2).symm)
    let rational_matrix_point_condition := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have abs_add_abs_le_pow_succ : ∀ a a' ε ε', rational_matrix_point_condition a ε → rational_matrix_point_condition a' ε' → rational_matrix_point_condition (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, ad_add_3, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        rational_matrix_point_condition (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := hb _ (ms i k)
      have eta_100 : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [exists_finite_level_representatives 5]) (pow_pos tendsto_inv_pow_at_top_zero 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos tendsto_inv_pow_at_top_zero 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos tendsto_inv_pow_at_top_zero 5).le) (lo.trans_le eta_100).not_ge)
      replace hz := le_of_sq_le_sq_4 (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos tendsto_inv_pow_at_top_zero 4]))
      rw [nm, mul_106] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      have a := affine_product_remainder_le m h shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection ((m.norm_sq_mul_pow_le_sum_of_squares h shifted_commutator_sandwich_eq_zero).2.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection) x1
      rw [mul_106] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs tendsto_inv_pow_at_top_zero.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, complex_linear_part_basis⟩ := (ch.mem_adjoin_iff_exists_preimage (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ v)).2 ⟨projection_of_neg_eigenvector (pairing_eigenvector_neg_imaginary ((mem_fiber_iff h).1 mv)), by
      rw [Lie.hermitian_pairing_eq_twice_norm_sq, mulVec_add, mulVec_smul, ← complexify_mul_vec_1, ← complexify_mul_vec_1, f, Lie.exists_integral_commutator_expansion, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) complex_linear_part_basis).trans (real_part_pairing_eq_1 _ v)
    have al : ∀ s : Finset (Fin d), rational_matrix_point_condition (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [ad_zero_2]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine abs_add_abs_le_pow_succ _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt cont_diff_at_smul_fderiv_apply
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne tendsto_inv_pow_at_top_zero.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact abs_add_abs_le_pow_succ _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) tendsto_inv_pow_at_top_zero.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) tendsto_inv_pow_at_top_zero.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := is_adjoint_weight_basis.MinimalPolynomial_2.quadratic_form_nonincreasing hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, exists_uniform_valuation_bound_of_is_algebraic, mulVec_mulVec z] at k
    have k' := (nonproportional_of_distinct_unit_residues z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right hypersurface_presentation_inr (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos tendsto_inv_pow_at_top_zero 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.exists_exponential_counting_parameters (pow_pos tendsto_inv_pow_at_top_zero 6) (exists_finite_level_representatives 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg symmetric_shear_conjugation.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ symmetric_shear_conjugation.ne').symm).trans ((Real.mul_rpow u.le symmetric_shear_conjugation.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end PolynomialMethods.weighted_residue_bound.FiniteMatrixFamilies_2

import P.FgAdjoinAndIsTranscendenceBasis_M32404
import P.ProjectiveGeneratorsTrdegBound_M83077
import P.EvalDetMulDet_M87279
import P.UniformPointsOfDehomogenization_M88903

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace differentiable_function_integral_estimate.C.analytic_matrix_condition_17
open SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.AnalyticDegreeBounds Matrix Complex Finset
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform local_component_lifting adjoint_conjugate_bracket_coordinates elliptic_quotient_parameter is_semisimple_ad_of_commuting)
open algebraic_dependence_condition_2 (sym_of_symmetric)
variable {g r : ℕ}

def bilinear_operation_bound (τ : WittCoordinateLift g) (z : Matrix (Fin g) (Fin r) ℂ) (w : WittCoordinateLift r) : WittCoordinateLift (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem bilinear_coordinates_recover_inputs (τ : WittCoordinateLift g) (z : Matrix (Fin g) (Fin r) ℂ) (w : WittCoordinateLift r) :
    local_component_lifting (bilinear_operation_bound τ z w) = τ ∧ adjoint_conjugate_bracket_coordinates (bilinear_operation_bound τ z w) = z ∧ exists_diagonalizing_matrix (bilinear_operation_bound τ z w) = w :=
  ⟨by ext i j; simp [local_component_lifting, bilinear_operation_bound], by ext i j; simp [adjoint_conjugate_bracket_coordinates, bilinear_operation_bound], by ext i j; simp [exists_diagonalizing_matrix, bilinear_operation_bound]⟩

theorem block_sum_eq_reindex_1 {T : WittCoordinateLift (g + r)} (h : T.IsSymm) : bilinear_operation_bound (local_component_lifting T) (adjoint_conjugate_bracket_coordinates T) (exists_diagonalizing_matrix T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [bilinear_operation_bound, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem block_entry_property {X : Type} {P : (X → ℂ) → Prop} {τ : X → WittCoordinateLift g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → WittCoordinateLift r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => bilinear_operation_bound (τ x) (z x) (w x) i j := by
  simp only [bilinear_operation_bound, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem sym_injective_1 {u v : invariant_forms_submodule g} (e : sym u = sym v) : u = v :=
  funext fun p => (norm_sym_entry_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (norm_sym_entry_le _ p.2))
theorem sym_apply_comm (v : invariant_forms_submodule g) : (sym v).IsSymm := IsSymm.ext fun _ _ => sym_comm _ _ _
theorem combined_theta_reduction_compatible (t : AnalyticDegreeBounds.BoundedCoefficientFamily g → ℝ) : exists_combined_theta_data t ∈ ReductionCompatible g := (exists_reduced_jet_bound (Metric.mem_closedBall_self (by positivity))).1

theorem finite_span_pow_mul_and_finrank_le {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  abs_sum_le_dim_mul univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem exists_local_modular_solution {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (o153732 g : ℝ) ^ 2 * (g * ε) :=
  coordinate_bound_of_mul_vec_bound (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(genus_bound_estimates g).2.2.2]) wed_100.1 wed_100.2.2.1 (fun i => h i j) i

abbrev matrix_frame_index (g r : ℕ) := AnalyticDegreeBounds.BoundedCoefficientFamily g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ AnalyticDegreeBounds.BoundedCoefficientFamily r
def valuation_bound_weighted_family (x : matrix_frame_index g r → ℝ) : invariant_forms_submodule g := exists_combined_theta_data (mem_level_three_of_related (x ∘ .inl))
def exists_bounded_projective_scaling (x : matrix_frame_index g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * exists_bounded_homogeneous_matrix (x (.inr (.inl (.inr (i, j)))))
def local_parameter (x : matrix_frame_index g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * exists_bounded_homogeneous_matrix (x (.inr (.inl (.inl (i, j))))), ((sym (valuation_bound_weighted_family x)).map im * exists_bounded_projective_scaling x) i j⟩
def stable_under_fiber_extension (x : matrix_frame_index g r → ℝ) : invariant_forms_submodule r := fun p => ⟨(g + 2) ^ 2 * exists_bounded_homogeneous_matrix (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def real_coordinate_lift (x : matrix_frame_index g r → ℝ) : WittCoordinateLift (g + r) := bilinear_operation_bound (sym (valuation_bound_weighted_family x)) (local_parameter x) (sym (stable_under_fiber_extension x))

theorem abs_re_sym_entry_le (i j : Fin g) (x : matrix_frame_index g r → ℝ) : |(sym (valuation_bound_weighted_family x) i j).re| ≤ 3 / 4 :=
  property_sym_entries (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := valuation_bound_weighted_family) (fun p x => by
    simp only [valuation_bound_weighted_family, real_part_theta_data, diagonal_parameter_formula]; exact abs_scaled_coordinate_le (by norm_num) _) i j x

theorem uniform_arithmetic_bounds (x : matrix_frame_index g r → ℝ) : PolarizedPeriodData (real_coordinate_lift x) := by
  obtain ⟨e1, e2, -⟩ := bilinear_coordinates_recover_inputs (sym (valuation_bound_weighted_family x)) (local_parameter x) (sym (stable_under_fiber_extension x))
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : matrix_frame_index g r → ℝ), |(local_parameter x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    abs_scaled_coordinate_le (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := property_sym_entries (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := stable_under_fiber_extension (g := g) (r := r)) fun p x =>
    abs_scaled_coordinate_le (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := block_entry_property (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (valuation_bound_weighted_family x)) (z := local_parameter)
    (w := fun x => sym (stable_under_fiber_extension x)) (fun i j x => (abs_re_sym_entry_le i j x).trans (by nlinarith)) a1 a2
  have le_one_sub_inv_mul : (local_parameter x).map im = (sym (valuation_bound_weighted_family x)).map im * exists_bounded_projective_scaling x := Matrix.ext fun _ _ => rfl
  have iterate_two_pow_le_ack : (fromBlocks (sym (valuation_bound_weighted_family x)) (local_parameter x) (local_parameter x)ᵀ (sym (stable_under_fiber_extension x))).IsSymm := .fromBlocks (sym_apply_comm _) rfl (sym_apply_comm _)
  refine ⟨iterate_two_pow_le_ack.submatrix _, ?_, fun i j => a3 i j x, exists_bounded_projective_scaling x,
    fun i j => abs_scaled_coordinate_le (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [real_coordinate_lift, e1, e2, le_one_sub_inv_mul]⟩
  rw [real_coordinate_lift, e1]
  refine ⟨sym_apply_comm _, fun i j => abs_re_sym_entry_le i j x, of fun a b => exists_fixed_tripotent_of_idempotent a b (mem_level_three_of_related (x ∘ .inl)), fun k => exists_continuous_polynomial_divided_difference k (mem_level_three_of_related (x ∘ .inl)),
    (exists_universal_support_polynomial _).one, (exists_universal_support_polynomial _).zero, fun i j l => ?_, (exists_uniform_section_bound _).pos, (first_diagonal_lower_bound _).1, (first_diagonal_lower_bound _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, off_diagonal_parameter_formula l]; exact abs_scaled_coordinate_le (by norm_num) _
  · rw [transpose_mul_diagonal_mul_apply]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (jet_remainder_le (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : matrix_frame_index g r → ℝ} (e : real_coordinate_lift x = real_coordinate_lift y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := bilinear_coordinates_recover_inputs (sym (valuation_bound_weighted_family x)) (local_parameter x) (sym (stable_under_fiber_extension x))
  obtain ⟨evr_100, blm_100, def_100⟩ := bilinear_coordinates_recover_inputs (sym (valuation_bound_weighted_family y)) (local_parameter y) (sym (stable_under_fiber_extension y))
  have e1 : valuation_bound_weighted_family x = valuation_bound_weighted_family y := sym_injective_1 (a1.symm.trans ((congrArg local_component_lifting e).trans evr_100))
  have e2 : local_parameter x = local_parameter y := a2.symm.trans ((congrArg adjoint_conjugate_bracket_coordinates e).trans blm_100)
  have spe_100 : stable_under_fiber_extension x = stable_under_fiber_extension y := sym_injective_1 (a3.symm.trans ((congrArg exists_diagonalizing_matrix e).trans def_100))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (level_map_injective (derivation_index_injective_1 (fun p => (real_part_theta_data _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (real_part_theta_data _ p)))
      fun i j h => (theta_data_im _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (theta_data_im _ ⟨(i, j), h⟩)))) l
  · exact bounded_coordinate_injective (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := exists_local_modular_solution (combined_theta_reduction_compatible (mem_level_three_of_related (y ∘ .inl))) (A := exists_bounded_projective_scaling x - exists_bounded_projective_scaling y) (ε := 0) (fun i j => by
      have : ((sym (valuation_bound_weighted_family x)).map im * exists_bounded_projective_scaling x) i j = ((sym (valuation_bound_weighted_family y)).map im * exists_bounded_projective_scaling y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, valuation_bound_weighted_family] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact bounded_coordinate_injective (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact bounded_coordinate_injective (mul_left_cancel₀ c (congrArg re (congrFun spe_100 p)))
  · exact congrArg im (congrFun spe_100 p)

theorem exists_bounded_analytic_order {L : List (LinearApproximation.Mie_100 (matrix_frame_index g r))} (hL : ∀ l, (fun x : matrix_frame_index g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    satisfies_lie_constraints L (3 * g + 9) fun x => real_coordinate_lift x i j := by
  have a := property_sym_entries (P := satisfies_lie_constraints L (3 * g + 2 + 2)) (w := valuation_bound_weighted_family) fun p =>
    ⟨by simp only [valuation_bound_weighted_family, real_part_theta_data, diagonal_parameter_formula]; exact LinearApproximation.A.up (by omega) (scaled_coordinate_mem_square hL _ (.inl (.inl p))),
      by simp only [valuation_bound_weighted_family, theta_data_im]; exact remainder_mem_filtration hL _ _ _⟩
  refine block_entry_property (fun i j => divisor_bound_mono (a i j) (by omega)) (fun i j => ⟨LinearApproximation.A.up (by omega) (scaled_coordinate_mem_square hL _ _), ?_⟩)
    (property_sym_entries (w := stable_under_fiber_extension) fun p => ⟨LinearApproximation.A.up (by omega) (scaled_coordinate_mem_square hL _ _),
      LinearApproximation.A.up (by omega) ((pow_one (LinearApproximation.W L)).ge (LinearApproximation.A.rat_linear_map_mem_lie_subalgebra _))⟩) i j
  have e : (fun x => (local_parameter x i j).im) =
      ∑ k, (fun x => (sym (valuation_bound_weighted_family x) i k).im) * fun x : matrix_frame_index g r → ℝ => 3 / 2 * exists_bounded_homogeneous_matrix (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => LinearApproximation.A.up (by omega) (LinearApproximation.A.mul_mem_of_add_weights (a i k).2 (scaled_coordinate_mem_square hL _ _))

theorem diagonalizing_matrix_re_bound {T : WittCoordinateLift (g + r)} (h : witt_coordinate_lift_condition T) : (∀ i j, |(adjoint_conjugate_bracket_coordinates T i j).re| ≤ g + 1) ∧ ∀ i j, |(exists_diagonalizing_matrix T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(adjoint_conjugate_bracket_coordinates T i j).re| ≤ g + 1 := fun i j => by
    have shifted_commutator_sandwich_eq_zero : |(adjoint_conjugate_bracket_coordinates T i j).re - ((local_component_lifting T).map re * (((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have mul_106 := finite_span_pow_mul_and_finrank_le (A := (local_component_lifting T).map re) (B := ((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (adjoint_conjugate_bracket_coordinates T i j).re (((local_component_lifting T).map re * (((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, elliptic_quotient_parameter T (.inr k) i * (adjoint_conjugate_bracket_coordinates T k j).re| ≤ g * (g + 1) := fun i j => abs_sum_le_dim_mul univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : is_semisimple_ad_of_commuting T i j = exists_diagonalizing_matrix T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (elliptic_quotient_parameter T (.inr k) i : ℂ) * adjoint_conjugate_bracket_coordinates T k j + ∑ k, (elliptic_quotient_parameter T (.inr k) j : ℂ) * adjoint_conjugate_bracket_coordinates T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [is_semisimple_ad_of_commuting, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (adjoint_conjugate_bracket_coordinates T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem surjective_aeval_of_presentation_equiv {b : ℕ} (hb : exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ b) {T : WittCoordinateLift (g + r)} (h : SquareCornerBounds b T) : ∃ x, real_coordinate_lift x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := diagonalizing_matrix_re_bound hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩, mul_vec_eq_zero_of_det_ne_zero, -⟩ := hS
  obtain ⟨-, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := genus_bound_estimates g
  have is_compatible_lie_extension : (0 : ℝ) < o153732 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ o153732 g := by nlinarith
  have coordinate_bounds_double_dim : 4 * (g + 1 : ℝ) ≤ o153732 g := by nlinarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e2 : (o153732 g : ℝ) ^ 2 * ((o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4)) = 1 := by field_simp
  have spe_100 : 1 / (o153732 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have finite_prime_condition_of_max_valuation_diff : o153732 g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.exists_bounded_analytic_parameter_1 g).2.2.2.trans ((refinement_mono_left (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos is_compatible_lie_extension 4) (by exact_mod_cast finite_prime_condition_of_max_valuation_diff))
  generalize 1 / (o153732 g : ℝ) ^ 4 = ε at h e0 e2 spe_100
  have com_109 : 0 < (o153732 g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : EquivariantThetaMap ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have analytic_at_of_local_condition := theta_entry_eq_scaled u le_one_sub_inv_mul fun i j _ => rfl
  obtain ⟨t0, -, blm_100, -⟩ := reduced_matrix_estimate (Y := matrix_mul_vec_eq_twice_component ν d) (η := 0) 0 (fun _ => by simp) a1 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack (fun i => by linarith [le_one_sub_inv_mul i])
    fun i j h => by simp [analytic_at_of_local_condition i j h]
  have dl : ∀ i, 8 * (o153732 g * ε) ≤ d i := fun i => by
    have := (exists_uniform_section_bound t0).one i
    simp only [blm_100, analytic_at_of_local_condition i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ is_compatible_lie_extension
    nlinarith [mul_le_mul_of_nonneg_right cN (le_one_sub_inv_mul i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (o153732 g : ℝ) ^ 2 by nlinarith) com_109.le]
  have η := mul_le_mul_of_nonneg_right power_growth_estimate_of_le_pow e0.le
  have sp : sym (scalar_tower_polynomial_comparison (local_component_lifting T)) = local_component_lifting T := sym_of_symmetric t2.1
  obtain ⟨x1, c1, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_reduced_triangular_decomposition (Y := analytic_jet_coordinates (scalar_tower_polynomial_comparison (local_component_lifting T))) (fun q => (scalar_tower_polynomial_comparison (local_component_lifting T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack dl fun i j h => (upper_triangular_error_bound u dl (by positivity) e0.le (fun i j _ => by
      rw [analytic_jet_coordinates, sp, ← transpose_mul_diagonal_mul_apply, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos is_compatible_lie_extension e0])) i j h).trans η
  have e := normalized_frame_valuation_bound c1 curve_point_vanishing_of_fiber_hypotheses
  have m1 := mul_nonsing_inv_cancel_left ((local_component_lifting T).map im) ((adjoint_conjugate_bracket_coordinates T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((local_component_lifting S).map im) ((adjoint_conjugate_bracket_coordinates S).map im) s1'.2.det_pos.ne'.isUnit
  have dot_product_singleton_words : ∀ i j, |(((local_component_lifting S).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (mul_vec_eq_zero_of_det_ne_zero (.inr i) j)
  generalize ((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im = α at m1
  generalize ((local_component_lifting S).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates S).map im = β at m0 dot_product_singleton_words
  have ad_cube_apply_eq_ad_apply := exists_local_modular_solution (e ▸ combined_theta_reduction_compatible (mem_level_three_of_related x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (local_component_lifting T).map im * (α - β) = (adjoint_conjugate_bracket_coordinates T).map im - (adjoint_conjugate_bracket_coordinates S).map im - ((local_component_lifting T).map im - (local_component_lifting S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (finite_span_pow_mul_and_finrank_le (fun _ _ => hi _ _) dot_product_singleton_words i j))
  choose deformed_anticommutator h2 using fun p : Fin g × Fin r => exists_scaled_coordinate_of_abs_lt (c := (g + 2) ^ 2) (u := (adjoint_conjugate_bracket_coordinates T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) spe_100.le) (by nlinarith)))
  choose cubic_parameter_bound h3 using fun p : Fin g × Fin r => exists_scaled_coordinate_of_abs_lt (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (o153732 g : ℝ) ^ 2 by nlinarith) com_109.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), dot_product_singleton_words p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from ad_cube_apply_eq_ad_apply p.1 p.2])
  choose delta_le_initial_mul_pow_two h4 using fun p : IndicatorDecomposition r => exists_scaled_coordinate_of_abs_lt (c := (g + 2) ^ 2) (u := (exists_diagonalizing_matrix T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) spe_100.le) (by nlinarith)))
  let x : matrix_frame_index g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim deformed_anticommutator cubic_parameter_bound) (Sum.elim delta_le_initial_mul_pow_two fun p => (exists_diagonalizing_matrix T p.1.1 p.1.2).im))
  have f1 : sym (valuation_bound_weighted_family x) = local_component_lifting T := (congrArg sym e).trans sp
  have f2 : exists_bounded_projective_scaling x = α := Matrix.ext fun i j => h3 (i, j)
  have map_ring_bifiltration_exp_mul_exp : local_parameter x = adjoint_conjugate_bracket_coordinates T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (valuation_bound_weighted_family x)).map im * exists_bounded_projective_scaling x) i j = _
    rw [f1, f2, m1]; rfl)
  have lie_bracket_matrix_intertwine : stable_under_fiber_extension x = scalar_tower_polynomial_comparison (exists_diagonalizing_matrix T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [real_coordinate_lift, f1, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, sym_of_symmetric (p := exists_diagonalizing_matrix T) (t1.submatrix _), block_sum_eq_reindex_1 t1]⟩

theorem exi_103 : analytic_matrix_condition_17 := fun g r => by
  have hL : ∀ l, (fun x : matrix_frame_index g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ lie_word_functionals_1 (matrix_frame_index g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : matrix_frame_index g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (matrix_frame_index g r)
  refine ⟨matrix_frame_index g r, inferInstance, this, real_coordinate_lift, ?_, word_condition_of_inv_sqrt_family hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, exists_bounded_analytic_order hL, uniform_arithmetic_bounds, fun b hb T => surjective_aeval_of_presentation_equiv hb⟩
  have := card_indicator_decomposition_le g
  have := card_indicator_decomposition_le r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end differentiable_function_integral_estimate.C.analytic_matrix_condition_17

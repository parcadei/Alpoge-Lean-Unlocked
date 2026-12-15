import P.AuxiliaryPolynomialBounds_M96979
import P.ProjectionEqOfBracketEqZero_M34072
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.CoordinateMapMulVec_M02392
import P.IsolateWeightComponent_M18827

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.CoefficientSpace
open Matrix finite_scale_index.L finite_scale_index.fib_100.ResidueMatrixSubmodule
variable {D : IsHypersurfacePresentation} {W : Submodule ℝ (complex_coordinate_condition D.n ℝ)} {N : ℝ} {e : transform_compatible D.n ℝ} {w t y : complex_coordinate_condition D.n ℝ}

structure IsScaledOrthogonalProjection (D : IsHypersurfacePresentation) (W : Submodule ℝ (complex_coordinate_condition D.n ℝ)) (N : ℝ) (e : transform_compatible D.n ℝ) : Prop where
  mem : ∀ w, e *ᵥ w ∈ W
  mul_vec_eq_zero_iff_of_intertwining : ∀ w, ∀ z ∈ W, (e *ᵥ w) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = N * (w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z)
  nd : ∀ w ∈ W, (∀ z ∈ W, w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = 0) → w = 0
theorem IsScaledOrthogonalProjection.exists_base_coordinates_of_galois_stable_line (h : IsScaledOrthogonalProjection D W N e) (m : w ∈ W) : e *ᵥ w = N • w := sub_eq_zero.1 (h.nd _ (sub_mem (h.mem w) (W.smul_mem _ m))
  fun _ k => by rw [sub_dotProduct, h.mul_vec_eq_zero_iff_of_intertwining w _ k, smul_dotProduct, smul_eq_mul, sub_self])
theorem IsScaledOrthogonalProjection.smooth_mollifier_commutator_deriv_bound (h : IsScaledOrthogonalProjection D W N e) (k : ∀ z ∈ W, ad D.L ℝ t *ᵥ z ∈ W) : Commute e (ad D.L ℝ t) := ext_iff_mulVec.2 fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.1 (h.nd _ (sub_mem (h.mem _) (k _ (h.mem z))) fun u m => by
    rw [sub_dotProduct, h.mul_vec_eq_zero_iff_of_intertwining _ u m, ad_skew_adjoint, ad_skew_adjoint, h.mul_vec_eq_zero_iff_of_intertwining _ _ (k u m), mul_neg, sub_self])
theorem IsScaledOrthogonalProjection.exists_rational_intertwiner_of_weight_vanishing (h : IsScaledOrthogonalProjection D W N e) (k : ∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) : Commute e (affine_map_intertwines D.L y) :=
  (Commute.one_right e).add_right (((h.smooth_mollifier_commutator_deriv_bound k).pow_right 2).smul_right _)
theorem trace_adjoint_mul_nonneg {n : ℕ} {Q M M' : transform_compatible n ℝ} (h : Q.PosDef) (s : Mᵀ * Q = Q * M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', -, e1, e2, -⟩ := exists_quadratic_lie_separator (T := 1) h (by rw [transpose_one, one_mul, mul_one])
  have spe_100 := mul_eq_one_comm.1 e1
  have finite_prime_condition_of_max_valuation_diff : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, spe_100, transpose_one]
  rw [show (M' * M).trace = ((P' * M * P)ᴴ * (P' * M * P)).trace by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      show Pᵀ * (Mᵀ * P'ᵀ) * (P' * M * P) = P' * (M' * M) * P by
        linear_combination (norm := noncomm_ring) Pᵀ * s * M * P - Pᵀ * Mᵀ * e2 * M * P + Pᵀ * e2 * M' * M * P +
          finite_prime_condition_of_max_valuation_diff * P' * M' * M * P, trace_mul_cycle, e1, one_mul]]
  exact ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    linear_combination (norm := noncomm_ring) P * trace_conjTranspose_mul_self_eq_zero_iff.1 z * P' - e1 * M * P * P' -
      M * e1⟩
theorem ad_trace_nonpos (h : y ∈ homogeneous_system_of_integral_extension D.L) {r : transform_compatible D.n ℝ} (s : rᵀ * finite_type_of_open_fiber_point D.L y = finite_type_of_open_fiber_point D.L y * r) (i : r * r = r) (x : complex_coordinate_condition D.n ℝ) :
    (ad D.L ℝ (affine_map_intertwines D.L y *ᵥ x) * ad D.L ℝ x * r).trace ≤ 0 ∧
      ((ad D.L ℝ (affine_map_intertwines D.L y *ᵥ x) * ad D.L ℝ x * r).trace = 0 → ad D.L ℝ x * r = 0) := by
  have a := parabolic_lie_automorphism_affine h.1 (affine_map_intertwines D.L y *ᵥ x)
  rw [hom_200 h] at a
  have k := trace_adjoint_mul_nonneg (M := ad D.L ℝ x * r) (M' := -(r * ad D.L ℝ (affine_map_intertwines D.L y *ᵥ x))) (fiber_matrix_pos_def h) (by
    rw [transpose_mul]
    simp only [finite_type_of_open_fiber_point] at s ⊢
    linear_combination (norm := noncomm_ring) -(rᵀ * transpose_ad_mul_eq_neg_mul_ad (L := D.L) x * affine_map_intertwines D.L y) - rᵀ * scaled_mul_mem_filtration D.L ℝ * a -
      s * ad D.L ℝ (affine_map_intertwines D.L y *ᵥ x))
  rwa [neg_mul, trace_neg, neg_nonneg, neg_eq_zero, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, i, ← mul_assoc] at k

theorem exists_quartic_duplication_matrix {U V : RootCorootAxioms D.n} (logarithmic_error_bound : D.lie_subspace_compatible U y) (le_valuation_subring_of_mem : D.lie_subspace_compatible V y) (le : V ≤ U)
    (id : ∀ x ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set V, ad D.L ℝ x *ᵥ z ∈ derivation_residue_set V) (pf : D.aev_100 V = V) {p T : transform_compatible D.n ℝ} {d : ℝ} (is_compatible_lie_extension : N ≠ 0)
    (d0 : d ≠ 0) (E : IsScaledOrthogonalProjection D (derivation_residue_set U) N e) (P : IsScaledOrthogonalProjection D (derivation_residue_set V) 1 p) (hT : ∀ a b, a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ T *ᵥ b =
      d * (ad D.L ℝ (e *ᵥ a) * ad D.L ℝ (e *ᵥ b) * p).trace) : p * T = T ∧ (∀ c, T *ᵥ c = 0 → p *ᵥ c = 0) ∧
    Tᵀ * finite_type_of_open_fiber_point D.L y = finite_type_of_open_fiber_point D.L y * T ∧ ∀ μ x, x ≠ 0 → T *ᵥ x = μ • x → |μ| ≤ |d| * N ^ 2 := by
  have h : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ logarithmic_error_bound.1
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) h).isUnit
  have l := derivation_residue_set_le_iff.2 le
  have c1 := fun a => P.smooth_mollifier_commutator_deriv_bound (id _ (E.mem a))
  have c2 := P.exists_rational_intertwiner_of_weight_vanishing (ad_mem_of_mem_derivation_residue le_valuation_subring_of_mem.2.2)
  have curve_point_vanishing_of_fiber_hypotheses := E.exists_rational_intertwiner_of_weight_vanishing (ad_mem_of_mem_derivation_residue logarithmic_error_bound.2.2)
  have uniform_bound_self_adjoint_integral_matrix : ∀ a b, a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ p *ᵥ b = (p *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ b := fun a b => by
    rw [scaled_pairing_comm _ b, ← one_mul (b ⬝ᵥ _), ← P.mul_vec_eq_zero_iff_of_intertwining b _ (P.mem a), scaled_pairing_comm (p *ᵥ b), P.mul_vec_eq_zero_iff_of_intertwining a _ (P.mem b), one_mul]
  have ii : p * p = p := ext_iff_mulVec.2 fun a => by rw [← mulVec_mulVec, P.exists_base_coordinates_of_galois_stable_line (P.mem a), one_smul]
  have map_zeta_ratio_inv_action : ∀ a, ad D.L ℝ (e *ᵥ p *ᵥ a) * p = ad D.L ℝ (e *ᵥ a) * p := fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec b, ← mulVec_mulVec b]
    refine sub_eq_zero.1 (P.nd _ (sub_mem (id _ (E.mem _) _ (P.mem b)) (id _ (E.mem _) _ (P.mem b))) fun z m => ?_)
    have k := id _ (l (P.mem b)) z m
    rw [sub_dotProduct, ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (e *ᵥ a), neg_dotProduct, neg_dotProduct, ad_skew_adjoint, ad_skew_adjoint, E.mul_vec_eq_zero_iff_of_intertwining _ _ (l k),
      E.mul_vec_eq_zero_iff_of_intertwining _ _ (l k), P.mul_vec_eq_zero_iff_of_intertwining _ _ k, one_mul, sub_self]
  have t1 : p * T = T := u.mul_left_cancel (exists_endomorphism_of_transcendence_basis fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, uniform_bound_self_adjoint_integral_matrix, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _),
      ← (c1 b).eq, ← mul_assoc (ad D.L ℝ _), ← mul_assoc (ad D.L ℝ _), map_zeta_ratio_inv_action])
  have t2 : T * p = T := u.mul_left_cancel (exists_endomorphism_of_transcendence_basis fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _), map_zeta_ratio_inv_action])
  have bracket_quadratic_form_le : ∀ a b, a ⬝ᵥ finite_type_of_open_fiber_point D.L y *ᵥ b = -((affine_map_intertwines D.L y *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ b) := fun a b => by
    rw [finite_type_of_open_fiber_point, ← transpose_intertwining_identity h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s : pᵀ * finite_type_of_open_fiber_point D.L y = finite_type_of_open_fiber_point D.L y * p := exists_endomorphism_of_transcendence_basis fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, bracket_quadratic_form_le, bracket_quadratic_form_le, uniform_bound_self_adjoint_integral_matrix, mulVec_mulVec a p, c2.eq,
      mulVec_mulVec a]
  have g : ∀ x ∈ derivation_residue_set V, x ⬝ᵥ finite_type_of_open_fiber_point D.L y *ᵥ T *ᵥ x =
      d * N ^ 2 * -(ad D.L ℝ (affine_map_intertwines D.L y *ᵥ x) * ad D.L ℝ x * p).trace := fun x m => by
    rw [bracket_quadratic_form_le, hT, mulVec_mulVec, curve_point_vanishing_of_fiber_hypotheses.eq, ← mulVec_mulVec, E.exists_base_coordinates_of_galois_stable_line (l m), mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, smul_mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  refine ⟨t1, fun c z => P.nd _ (P.mem c) fun x m => ?_, exists_endomorphism_of_transcendence_basis fun a b => ?_, fun μ x x0 k => ?_⟩
  · have k := g _ (P.mem c)
    rw [mulVec_mulVec c T, t2, z, mulVec_zero, dotProduct_zero] at k
    replace k := (ad_trace_nonpos h s ii _).2 (neg_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left (mul_ne_zero d0 (pow_ne_zero 2 is_compatible_lie_extension))))
    refine (toBilin'_apply' _ _ _).symm.trans ((mul_vec_mem_of_generators (W := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℝ) (p *ᵥ c)))).2
      (fun v a => ?_) m)
    rw [← pf] at a
    induction a using Submodule.span_induction with
    | mem v a =>
      obtain ⟨a, a1, b, -, rfl⟩ := a
      refine (toBilin'_apply' _ _ _).trans (neg_eq_zero.1 ?_)
      rw [← real_ad_rat, ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, ← one_smul ℝ (cartier_operator_of_perfect_field a), ← P.exists_base_coordinates_of_galois_stable_line (rational_cast_mem_real_span a1), mulVec_mulVec, k, zero_mulVec, neg_zero,
        zero_dotProduct]
    | zero => exact (show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero).symm ▸ zero_mem _
    | add v w _ _ a b => exact (perfect_field_map_add v w).symm ▸ add_mem a b
    | smul r w _ a => exact (show cartier_operator_of_perfect_field (r • w) = (r : ℝ) • cartier_operator_of_perfect_field w from funext fun i => Rat.cast_mul _ _).symm ▸
        Submodule.smul_mem _ _ a
  · have k : ∀ a, ad D.L ℝ (e *ᵥ affine_map_intertwines D.L y *ᵥ a) = affine_map_intertwines D.L y * ad D.L ℝ (e *ᵥ a) * affine_map_intertwines D.L y := fun a => by
      rw [mulVec_mulVec, curve_point_vanishing_of_fiber_hypotheses.eq, ← mulVec_mulVec, (parabolic_lie_automorphism_affine h.1).adjoint_matrix_eq (intertwiner_mul_self h.1)]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, bracket_quadratic_form_le a, finite_type_of_open_fiber_point, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, scaled_pairing_comm, hT, hT, k, k, mul_assoc (_ * ad D.L ℝ (e *ᵥ a)), mul_assoc (_ * ad D.L ℝ (e *ᵥ a)),
      trace_mul_comm (_ * ad D.L ℝ (e *ᵥ a)) (_ * _ * _), mul_assoc _ p, (c2.mul_right (c1 a)).eq]
    simp only [mul_assoc]
  obtain rfl | mu_ne_zero := eq_or_ne μ 0
  · rw [abs_zero]; positivity
  have a := g x (((derivation_residue_set V).smul_mem_iff mu_ne_zero).1 (by rw [← k, ← t1, ← mulVec_mulVec]; exact P.mem _))
  have b := (ad_trace_nonpos h s ii x).1
  have c := (ad_trace_nonpos h (r := 1 - p) (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, s, one_mul, mul_one])
    (by rw [sub_mul, mul_sub p, ii, one_mul, mul_one, sub_self, sub_zero]) x).1
  have o := (fiber_matrix_pos_def h).dotProduct_mulVec_pos x0
  rw [mul_sub, mul_one, trace_sub, ← dot_killing_mul_vec_eq_trace_2, ← neg_eq_iff_eq_neg.2 (bracket_quadratic_form_le x x)] at c
  rw [star_trivial] at o
  rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at a
  refine le_of_mul_le_mul_right ?_ o
  rw [← abs_of_pos o, ← abs_mul, a, abs_of_pos o, abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (neg_nonneg.2 b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds := by
  intro D
  refine ⟨((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) * D.n, fun U V y N logarithmic_error_bound le_valuation_subring_of_mem le id pf exi_145 => ?_⟩
  obtain ⟨v, complex_coordinate_components⟩ := fib_100.exists_homogeneous_metric_data_1 exi_145
  obtain ⟨M, w, exists_uniform_valuation_bound_of_is_algebraic⟩ := exists_homogeneous_metric_data_2 le_valuation_subring_of_mem
  have M0 : (M : ℝ) ≠ 0 := (fib_100.InvariantSubmodule.ad_sq_sub_two_i_smul_ad_eq_zero exists_uniform_valuation_bound_of_is_algebraic).ne'
  have E : IsScaledOrthogonalProjection D (derivation_residue_set U) N (projective_line_zero_count v) := ⟨fib_100.InvariantSubmodule.analytic_composition_bound complex_coordinate_components, fun a _ m => fib_100.InvariantSubmodule.ana_101 complex_coordinate_components a m, pairing_radical_eq_zero logarithmic_error_bound⟩
  have P0 : IsScaledOrthogonalProjection D (derivation_residue_set V) M (projective_line_zero_count w) := ⟨fib_100.InvariantSubmodule.analytic_composition_bound exists_uniform_valuation_bound_of_is_algebraic, fun a _ m => fib_100.InvariantSubmodule.ana_101 exists_uniform_valuation_bound_of_is_algebraic a m, pairing_radical_eq_zero le_valuation_subring_of_mem⟩
  have P : IsScaledOrthogonalProjection D (derivation_residue_set V) 1 ((M : ℝ)⁻¹ • projective_line_zero_count w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.mul_vec_eq_zero_iff_of_intertwining a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have definable_coordinate_bounds : ∀ S : transform_compatible D.n ℤ, (projective_line_zero_count S * ((M : ℝ)⁻¹ • projective_line_zero_count w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (fib_100.InvariantSubmodule.trace_real_matrix_of_int _)
  generalize (M : ℝ)⁻¹ • projective_line_zero_count w = p at P definable_coordinate_bounds
  replace id : ∀ x ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set V, ad D.L ℝ x *ᵥ z ∈ derivation_residue_set V := ad_mem_of_rational_generators fun x a z b => rational_cast_mem_real_span (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : transform_compatible D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (projective_line_zero_count v *ᵥ a) * ad D.L ℝ (projective_line_zero_count v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (projective_line_zero_count v).mulVecLin) (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (projective_line_zero_count v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (projective_line_zero_count v *ᵥ Pi.single i 1) = projective_line_zero_count (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [map_ad_int_eq_real]
      exact congrArg _ (funext fun j => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (projective_line_zero_count v *ᵥ Pi.single i 1) * ad D.L ℝ (projective_line_zero_count v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.exists_base_coordinates_of_galois_stable_line, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (SiegelGeometry.IntegralMatrixLattices.exists_integer_trace_1 _ p _ c (definable_coordinate_bounds _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have exists_unimodular_congr_lower_bound_of_diag : projective_line_zero_count (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℝ := rfl
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := exists_quartic_duplication_matrix logarithmic_error_bound le_valuation_subring_of_mem le id pf (T := projective_line_zero_count ((scaled_mul_mem_filtration D.L ℤ).adjugate * of g)) (d := (scaled_mul_mem_filtration D.L ℤ).det)
    (fib_100.InvariantSubmodule.ad_sq_sub_two_i_smul_ad_eq_zero complex_coordinate_components).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (killing_det_ne_zero D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← exists_unimodular_congr_lower_bound_of_diag, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show projective_line_zero_count (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (scaled_mul_mem_filtration D.L ℤ).adjugate * of g = T, (scaled_mul_mem_filtration D.L ℤ).det = d at t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level ⊢
  have blm_100 : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, power_growth_estimate_of_le_pow⟩ := SiegelGeometry.IntegralMatrixLattices.exists_bounded_commuting_matrix T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans blm_100))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (SiegelGeometry.IntegralMatrixLattices.isolate_weight_component _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := exists_quadratic_lie_separator (fiber_matrix_pos_def (connectedComponentIn_subset _ _ logarithmic_error_bound.1)) matrix_submodule_bound_combined
      have spe_100 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have finite_prime_condition_of_max_valuation_diff := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (projective_line_zero_count T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at finite_prime_condition_of_max_valuation_diff
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, spe_100, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at finite_prime_condition_of_max_valuation_diff
      rw [← mul_right_cancel₀ hi finite_prime_condition_of_max_valuation_diff, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (integral_base_of_positive_level _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, spe_100, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, spe_100, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have valuation_of_lie_reduction_1 : ∀ k c, projective_line_zero_count T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (projective_line_zero_count T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, mem_residue_set_iff.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [coordinate_map_mul_vec, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.mul_vec_eq_zero_iff_of_intertwining (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((N' : ℤ) • (1 : transform_compatible D.n ℤ) - T * S) *ᵥ a))) _ (rational_cast_mem_real_span m)
    rw [valuation_of_lie_reduction_1 k _ (by rw [coordinate_map_mul_vec, mulVec_mulVec, ← map_pow, ← map_mul, power_growth_estimate_of_le_pow, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      local_approximation_bound.real_cast_bilinear_form, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])).trans (Rat.cast_eq_zero.1 e.symm)

end finite_scale_index.H.CoefficientSpace

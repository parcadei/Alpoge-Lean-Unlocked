import P.ExistsMonicDivisionDegreeBound_M57049
import P.ScaledMulMemFiltration_M84421
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.ExistsExponentialSummability_M08397

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixNorms
open Matrix Complex Filter Topology finite_scale_index.L
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {e : transform_compatible D.n ℝ} {y : complex_coordinate_condition D.n ℝ}

theorem homogeneous_quotient_span_eq_iff (a w : complex_coordinate_condition D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (scaled_mul_mem_filtration D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * scaled_mul_mem_filtration D.L ℂ =
      scaled_mul_mem_filtration D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * transpose_ad_mul_eq_neg_mul_ad (L := D.L) a -
      (ad D.L ℂ w)ᵀ * transpose_ad_mul_eq_neg_mul_ad (L := D.L) a * ad D.L ℂ a + transpose_ad_mul_eq_neg_mul_ad (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (scaled_mul_mem_filtration D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem constant_coeff_matrix_eq_one {n : ℕ} (i : Fin n) : (Pi.single i 1 : complex_coordinate_condition n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) := funext fun j => by
  simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite ofReal]
theorem has_deriv_at_ad_apply {u v : ℝ → complex_coordinate_condition D.n ℂ} {u' v' : complex_coordinate_condition D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem exists_column_choice_for_det_product {P : complex_coordinate_condition D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (block_mem_lie_algebra_iff x)) (Z : complex_coordinate_condition D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → complex_coordinate_condition D.n ℂ, u 0 = block_mem_lie_algebra_iff x ∧ HasDerivAt u (ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ block_mem_lie_algebra_iff x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => block_mem_lie_algebra_iff (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (has_deriv_at_linear_exp_action _ x (complexify_coordinates _)).congr_deriv (complex_structure_intertwines_adjoint Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_exp_smul_1 _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← ad_smul_of_comm_ring]; exact exp_ad_mem _ m.1⟩).eventually m.2⟩
variable (y) in
def complex_vector_locus : Set (complex_coordinate_condition D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ w + ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ w = 0}
theorem ad_preserves_vector_locus (Z : complex_coordinate_condition D.n ℝ) : ∀ w ∈ complex_vector_locus y, ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ w ∈ complex_vector_locus y := fun w m =>
  (exists_column_choice_for_det_product (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := has_deriv_at_ad_apply d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (has_deriv_at_ad_apply d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem block_difference_mem_vector_locus {g : transform_compatible D.n ℂ} (a : N.ProductFieldAutomorphism D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.real_pair_transform_condition D g x x) (Z : complex_coordinate_condition D.n ℝ) :
    g *ᵥ block_mem_lie_algebra_iff Z - block_mem_lie_algebra_iff Z ∈ complex_vector_locus y := by
  refine (exists_column_choice_for_det_product (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact bounded_lattice_pairs_of_mem.wt (coordinate_condition_of_mem (mem_homogeneous_system_1 m.1)) (by rw [bounded_lattice_pairs_of_mem, ← hypersurface_evaluation_eq]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ block_mem_lie_algebra_iff x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((has_deriv_at_ad_apply d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ block_mem_lie_algebra_iff Z - block_mem_lie_algebra_iff Z)) (eventually_plane_integral_estimate (coordinate_condition_of_mem (mem_homogeneous_system_1 m)) (W := ad D.L ℂ (block_mem_lie_algebra_iff x - g *ᵥ block_mem_lie_algebra_iff x)) (by
    rw [← ad_corrected_block_eq_commutator, corrected_block_apply, smul_mulVec, z, ad_neg_2])).2.1
  have r : I • ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ ad D.L ℂ (g *ᵥ block_mem_lie_algebra_iff Z - block_mem_lie_algebra_iff Z) *ᵥ g *ᵥ block_mem_lie_algebra_iff x = -(ad D.L ℂ (g *ᵥ block_mem_lie_algebra_iff Z - block_mem_lie_algebra_iff Z) *ᵥ g *ᵥ block_mem_lie_algebra_iff x) := by
    have z := congrArg (ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ ·) z
    simp only [ad_mul_vec_eq_commutator, ad_sub_1, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ block_mem_lie_algebra_iff Z - block_mem_lie_algebra_iff Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ block_mem_lie_algebra_iff x = ad D.L ℂ (block_mem_lie_algebra_iff x - g *ᵥ block_mem_lie_algebra_iff x) *ᵥ w - ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ w by
    rw [ad_sub_1, sub_mulVec, ad_mul_vec_eq_neg_swap w]; abel] at r
  have r := congrArg (ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (ad_cube_eq_neg (mem_homogeneous_system_1 m))
  simp only [algebra_transform_1, corrected_block_apply, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (block_mem_lie_algebra_iff x - g *ᵥ block_mem_lie_algebra_iff x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ q + I • ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : admissible_transform D e)
include h
theorem block_matrix_complexity_bound : ind_102 D (e.map ofReal) := (conjugate_commutation_criterion h).map ofRealHom
theorem eval_eq_zero_of_mapped_theta_vanishing (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (complex_coordinate_condition D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ w + ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (complex_coordinate_condition D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, complexify_coordinates _ v ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (block_mem_lie_algebra_iff y) * ad D.L ℂ w) +
      ad D.L ℂ (block_mem_lie_algebra_iff y) * ad D.L ℂ (block_mem_lie_algebra_iff y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, ad_mul_vec_eq_neg_swap w, constant_coeff_matrix_eq_one, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, homogeneous_quotient_span_eq_iff, add_zero, trace_smul, trace_zero, ← dot_killing_mul_vec_eq_trace_2] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : exists_generic_point_of_prime D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (map_mem_valuation_subring_iff (mem_homogeneous_system_1 hy)).1.le ((orbit_eq_of_mem hy).ge p)
    obtain ⟨Y, -, r, -⟩ := exists_normalized_orbit_representative (mem_homogeneous_system_1 hy) q
    exact r ▸ (N.ContinuousMatrix.exp_ad_mul_vec.1 _ _).2.1 S (fun v a w p => by
      rw [← block_coordinates_eq_real, ← complex_structure_intertwines_adjoint, IsHypersurfacePresentation.complex_structure_intertwine, ad_skew_adjoint, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (block_matrix_complexity_bound h).scaled_mul_mem_filtration, ← mulVec_mulVec]
theorem map_mul_vec_fixed (hy : y ∈ D.X) : e.map ofReal *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y := by rw [← complexify_mul_vec_1, h.1 y hy]
theorem corrected_block_intertwines_1 (hy : y ∈ D.X) : e.map ofReal * D.exi_101 y = D.exi_101 y := by
  rw [IsHypersurfacePresentation.exi_101, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, IsHypersurfacePresentation.complex_structure_intertwine, ← (block_matrix_complexity_bound h).ad, map_mul_vec_fixed h hy]
theorem exists_alg_equiv_of_fixed_values (c : RationalAndLocalMatrixData D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := corrected_block_intertwines_1 h m'
  have block_matrix_complexity_bound := block_matrix_complexity_bound h
  have affine_product_remainder_le : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [sq_le_sum_norm_pow_sq h]; rfl)
  have id := fun W => eval_eq_zero_of_mapped_theta_vanishing h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : ind_102 D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * block_matrix_complexity_bound (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : ind_102 D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.exi_101 c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.exi_101 c.y).map c.σ - g * o - i' * (D.exi_101 c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [IsHypersurfacePresentation.exi_101, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        IsHypersurfacePresentation.complex_structure_intertwine, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, affine_product_remainder_le] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - block_matrix_complexity_bound.commute_local_parameter_pow c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem real_matrix_estimate_1 : analytic_continuity_condition_6 := fun D e h => ⟨sq_le_sum_norm_pow_sq h, fun x => ⟨((block_matrix_complexity_bound h).ad x).symm, (block_matrix_complexity_bound h x).trans ((block_matrix_complexity_bound h).ad x).symm⟩, exists_alg_equiv_of_fixed_values h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.real_pair_transform_condition, N.real_pair_transform_condition, ← map_mul_vec_fixed h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (block_matrix_complexity_bound h _)).add_left ((Commute.pow_left (block_matrix_complexity_bound h _) 2).smul_left _)
    have k : ∀ g, D.exi_101 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.exi_101 D.y₀ =
        D.exi_101 D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.exi_101 D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.exi_101 D.y₀ * g * c * D.exi_101 D.y₀ - D.exi_101 D.y₀ * g * D.e2 (D.co D.y₀ y) * corrected_block_intertwines_1 h base_point_mem_1
    rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, constant_coeff_matrix_eq_one]
      exact eval_eq_zero_of_mapped_theta_vanishing h hy (neg_ne_zero.2 I_ne_zero) ad_preserves_vector_locus (fun w m => m.self_of_nhdsWithin hy) _ (block_difference_mem_vector_locus a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * scaled_mul_mem_filtration D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (killing_det_ne_zero D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (block_matrix_complexity_bound h).scaled_mul_mem_filtration, ← mul_assoc, ← transpose_mul, z]⟩⟩

end finite_scale_index.analytic_matrix_data.MatrixNorms

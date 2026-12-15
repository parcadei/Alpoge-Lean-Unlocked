import P.DifferentialGeneratingSystem_M87528

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix IsHypersurfacePresentation K Polynomial IsLocalRing
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open E (complex_linear_map_of_rational)

theorem exists_padic_embedding {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem padic_norm_int_eq_one_of_small {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem exists_padic_preimage_of_fixed {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, h_ne_zero_33, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have pair_eq_code_of_equality := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at pair_eq_code_of_equality f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have exists_uniform_adjoint_residual_bound : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := exists_uniform_adjoint_residual_bound θ i
  obtain ⟨w, hw⟩ := exists_uniform_adjoint_residual_bound _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.valuation_le_pow_of_mem_pow _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← comap_valuation_lt_one_iff]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have symmetric_shear_conjugation : aeval θ f = 0 := Subtype.ext ((ev f).trans pair_eq_code_of_equality)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (padic_norm_int_eq_one_of_small h_ne_zero_33 (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero prod_vars_is_homogeneous).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := residue_frobenius_iterate e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, symmetric_shear_conjugation, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans symmetric_shear_conjugation)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [map_zeta_ratio_inv_action, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (determinant_product_equations_of_fintype.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.valuation_le_pow_of_mem_pow _).2 (by rw [← x, n, norm_div, padic_norm_int_eq_one_of_small d0 (by omega), div_one]; exact z.2)⟩

variable {H : WeightedLieBasis n l}
theorem exists_diagonal_with_prescribed_norms {t : transform_compatible n ℚ_[p]} (h : t ∈ growth_subalgebra.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : complex_coordinate_condition n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem diagonal_weight_element_exists (σ : growth_subalgebra.Std H) (ν : Fin l → ℤ) : ∃ h : complex_coordinate_condition n ℂ, growth_subalgebra.LocalProjectiveCoordinates H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : growth_subalgebra.PairedRepresentationBounds H ℂ := σ.g_of_lefschetz_and_symmetric_operators le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.paired_bounds_of_parity_reduction (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.ad_smul_of_comm_ring, growth_subalgebra.coeff_derivative_recurrence, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.transfer_invariant_valuation_predicate i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.ultrametric_theta_torsion_criterion (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem diagonal_of_fixed_coordinates (σ : growth_subalgebra.Std H) {g : transform_compatible n ℂ} (a : SurjectiveParabolicLieEndomorphism H.L g) (f : ∀ x, growth_subalgebra.LocalProjectiveCoordinates H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := diagonal_weight_element_exists σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem parabolic_automorphism_conjugate {R : Type} [CommRing R] {L L' : IntegralLieBracket n} {P Q g : transform_compatible n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : SurjectiveParabolicLieEndomorphism L' g) : SurjectiveParabolicLieEndomorphism L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : IsHypersurfacePresentation}
variable (D p) in
def BoundedCentralizerWitness : Submonoid (transform_compatible D.n ℚ) where
  carrier := {β | (∃ j, WeightedPullbackData D D (p ^ j) β) ∧ skew_adjoint_of_hermitian_contraction p β ∈ exists_subgroup_matrix_decomposition D p 3}
  one_mem' := ⟨⟨0, orbit_approximation_even_scale⟩, by rw [endpoint_order_one]; exact one_mem_matrix_set⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact weighted_pullback_comp a a'⟩, by rw [local_matrix_map_mul]; exact mul_mem_matrix_set b b'⟩
theorem padic_matrix_closure_membership (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (not_countable_image_ball : E.UnitRatioConditions D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((BoundedCentralizerWitness p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', le_one_sub_inv_mul, iterate_two_pow_le_ack⟩, iterate_ack_le_higher_ack⟩, a7⟩ := analytic_polynomial_of_matrix_bounds D p 3 Z not_countable_image_ball three_pos (curve_point_vanishing_of_fiber_hypotheses h3) z ε ε0
  have k := weighted_pullback_self_iff.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, inv_mem_atlas_of_nonzero_value a1 a3, ⟨A, le_one_sub_inv_mul⟩, A', iterate_two_pow_le_ack⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, projection_mem_subgroup k iterate_ack_le_higher_ack⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem exists_coprime_denominator {d : ℕ} {α : transform_compatible D.n ℚ} (h : WeightedPullbackData D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ WeightedPullbackData D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 h
  obtain ⟨d, A, d0, d1, e⟩ := exists_local_integral_of_valuation_mem (p := 0) {⟨⟨p, prod_vars_is_homogeneous⟩, prod_vars_is_homogeneous.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (prod_vars_is_homogeneous.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.killing_det_ne_zero D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : transform_compatible D.n ℤ), pairing_condition_of_abs_det_le (s • A) = (s : ℚ) • pairing_condition_of_abs_det_le A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), weighted_pullback_self_iff.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show pairing_condition_of_abs_det_le A.adjugate = (pairing_condition_of_abs_det_le A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem exists_bounded_centralizer_factors (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (not_countable_image_ball : E.UnitRatioConditions D) (h3 : 3 < p) {v : transform_compatible D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : transform_compatible D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ BoundedCentralizerWitness p D, ∀ i j, ‖(A * complex_linear_map_of_rational γ * B : transform_compatible D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : transform_compatible D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, deformed_anticommutator, rfl⟩ := _root_.mem_closure_iff.1 (padic_matrix_closure_membership analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, deformed_anticommutator, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem hypersurface_bound_of_jacobian {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem diagonal_mem_matrix {V : ValuationSubring ℂ} {d : complex_coordinate_condition n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem fixes_complex_span {𝔱 : RootCorootAxioms n} {β : transform_compatible n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : complex_coordinate_condition n ℂ} (m : x ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition n ℝ)))) :
    intermediate_field_of_polynomial_hypotheses β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (intermediate_field_of_polynomial_hypotheses β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : exists_positive_trace_ratio β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_positive_trace_ratio β).mulVecLin .id)).2
    (fun a m => (L.lifted_matrix_mul_vec β a).trans (congrArg cartier_operator_of_perfect_field (h a m))) m)
  have e : intermediate_field_of_polynomial_hypotheses β = (exists_positive_trace_ratio β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show intermediate_field_of_polynomial_hypotheses β *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y
  rw [e, ← L.complexify_mul_vec_1, this]
theorem projective_span_of_matrix_algebra {C : D.LevelIndexedCoordinateFamily} (e : RationalMatrixAlgebraConditions D C p) {H : WeightedLieBasis D.n l} (σ : growth_subalgebra.Std H) {P Q : transform_compatible D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (coeff_add_2 : ∀ x, growth_subalgebra.LocalProjectiveCoordinates H x → P *ᵥ x ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set e.𝔱 : Set (complex_coordinate_condition D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ BoundedCentralizerWitness p D, ∃ w, intermediate_field_of_polynomial_hypotheses β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := diagonal_weight_element_exists σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have matrix_difference_condition := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : transform_compatible D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, h_le_6287⟩, h_le_977, h_le_4920, h_le_8825⟩ := e.weighted_monomial_mem.difference_eq_sum_self_pairings _ (coeff_add_2 _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (matrix_difference_condition c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : intermediate_field_of_polynomial_hypotheses β * P = P * diagonal (Q * intermediate_field_of_polynomial_hypotheses β * P).diag := by
    rw [diagonal_of_fixed_coordinates σ (parabolic_automorphism_conjugate (g := intermediate_field_of_polynomial_hypotheses β) i₀ e₀ (map_ad_intertwining (Rat.castHom ℂ) h_le_6287.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, fixes_complex_span h_le_977 (coeff_add_2 x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, h_le_6287⟩, projection_mem_subgroup h_le_6287 h_le_4920⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, h_le_8825 _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (matrix_difference_condition (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem prime_matrix_of_intermediate_field (rel : growth_subalgebra.siegel_family_number_field_valuation_condition) (aut : growth_subalgebra.zilber_pink_height_bound_13) (exists_adjoint_orbit_coordinates : growth_subalgebra.valuation_ring_membership_and_factorization) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (exists_generators_and_derivations : exists_compatible_level_operators) : uniform_good_reduction_at_prime_1 := fun D C g s => by
  have not_countable_image_ball := (exists_generators_and_derivations D _ s g.exi_138).1
  obtain ⟨σ, u₀, al, e₀, coeff_add_2⟩ := g.exists_generators_and_derivations
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, exists_adjoint_orbit_coordinates⟩ := exists_adjoint_orbit_coordinates _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_loc_18757⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : transform_compatible D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => exists_padic_preimage_of_fixed (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => exists_padic_preimage_of_fixed (h_loc_18757 x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := exists_padic_embedding e.toLoc
  have projective_realization_bound : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toLocalSubgroupData.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q has_maximal_galois_displacement weighted_value_condition using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ projective_realization_bound i j)
  obtain ⟨P, scaled_corrections_mem_valuation_subring⟩ : ∃ P, ι.mapMatrix P = e.toLocalSubgroupData.P₀ := ⟨P, Matrix.ext scaled_corrections_mem_valuation_subring⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext has_maximal_galois_displacement⟩
  rw [← scaled_corrections_mem_valuation_subring] at e₀ coeff_add_2 i₀ BinaryPolynomial_1
  have weighted_polynomial_degree : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := weighted_polynomial_degree (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toLocalSubgroupData.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => weighted_polynomial_degree (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), map_matrix_ad, map_matrix_ad, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have complexify_matrix_1 : ∀ β, ι.mapMatrix (φ β) = intermediate_field_of_polynomial_hypotheses β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → growth_subalgebra.AffineRelationSystem c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.valuation_le_pow_of_mem_pow _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (prod_vars_is_homogeneous.coprime_iff_not_dvd.2 (mt prod_vars_is_homogeneous.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_loc_15063 : ∀ c, c < p → growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_loc_15063 c₁ (by omega))
  obtain ⟨-, add_le_mul_add_div, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((aut _ (h_loc_15063 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (mul_inv_eq_one_of_weighted_pullback h)).map φ)).mul (.of_mul_eq_one _ i₁), parabolic_automorphism_conjugate i₁ e₁ (map_ad_intertwining _ h.2.1.1)⟩).exists
  obtain ⟨k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := (r2 k (r1 ▸ shifted_commutator_sandwich_eq_zero)).2.2
  obtain ⟨u, u1, t, t1, k₀, connected_invariant_open_comparison, rfl⟩ := (exists_adjoint_orbit_coordinates ⊤ _ _ (ok c₃ (by omega)) k' ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2
  obtain ⟨k₁, card_orthogonal_set_le, differential_generating_system_seven⟩ := (add_le_mul_add_div k₀ connected_invariant_open_comparison).2.2
  obtain ⟨b, evr_100, blm_100⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← blm_100, mul_smul, mul_106, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← differential_generating_system_seven, ← mul_assoc (u * t),
      ← mul_assoc k, scaled_product_le_scaled_sq, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem evr_100 (intCast_mem _ _)) (add_le_mul_add_div k₁ card_orthogonal_set_le).2.1
  obtain ⟨v, v1, v2⟩ := exists_intertwiner_of_ad_equivariant i₁ e₁ (standard_subgroup_le σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := exists_diagonal_with_prescribed_norms t1
  obtain ⟨β, h_le_6287, w, dg, h_le_977⟩ := projective_span_of_matrix_algebra e σ i₀ e₀ coeff_add_2 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero
  have h_lt_532 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonal_mem_matrix fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toLocalSubgroupData.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (h_le_977 i) ((e.valuation_le_pow_of_mem_pow _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have finite_place_chordal_distance_properties : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomial_1
  have galois_extension_condition_3 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := weighted_value_condition
  have m₃ := mul_mem (mul_mem (mul_mem finite_place_chordal_distance_properties m₁) m₂) galois_extension_condition_3
  rw [map_mul, map_mul, map_mul, map_mul, hypersurface_bound_of_jacobian (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [complexify_matrix_1, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_lt_532 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, deformed_anticommutator, x1⟩ := exists_bounded_centralizer_factors analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.valuation_le_pow_of_mem_pow _).1 (m₃ i j))
  obtain ⟨⟨j, mixed_anticommutator_eq_scaled_delta⟩, y2⟩ := mul_mem deformed_anticommutator h_le_6287
  obtain ⟨d', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_coprime_denominator (p := p) (weighted_pullback_comp h mixed_anticommutator_eq_scaled_delta) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, exists_left_inverse_pullback mixed_anticommutator_eq_scaled_delta, eqv_of_affine_relation three_pos (by rw [← inv_skew_adjoint_eq mixed_anticommutator_eq_scaled_delta, endpoint_order_one]; exact (inv_mem_matrix_set h3 y2).2.1),
    by rw [mul_assoc, mul_inv_eq_one_of_weighted_pullback mixed_anticommutator_eq_scaled_delta, mul_one]⟩

end finite_scale_index.RankedValueSpace.B

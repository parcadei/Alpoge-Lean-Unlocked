import P.ExistsGeometricBoundOfGenerators_M01388
import P.MemPeriodLatticeIff_M92043

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Eff_100 Matrix CategoryTheory

variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {g k N m : ℕ} (X : AbelianUniformizationData A σ g k N m)

namespace AbelianUniformizationData

noncomputable def exists_ring_model_of_galois_rat_func : V (Fin g) →+ WittCoordinateLift A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ eve_101 X.Ω x)) fun a b => by rw [scale_estimate_add, mulVec_add, map_add]

private def exists_geometric_bound_of_generators : is_dependent_over_set.SmoothCoordinateFrame A.X (Fin m) :=
  let c := X.exists_curve_derivation_bound
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem galois_model_surjective : Function.Surjective X.exists_ring_model_of_galois_rat_func := fun Q => by
  obtain ⟨v, rfl⟩ := X.exp_parameter_spec.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem map_smul_lattice_eq_zero (l) : X.exists_ring_model_of_galois_rat_func ((k : ℝ) • exists_kernel_vector_or_bounded_multiplier l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (finite_place_sum.ControlledFiberMap.period_map_eq_mul_vec X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem weighted_frame_of_homogeneous_eval (l) : Wei_100 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.analytic_ball_subalgebra l, fun v => X.periodic l _ (Eq.trans (congrArg X.exists_ring_model_of_galois_rat_func (by ext <;> simp [exists_kernel_vector_or_bounded_multiplier] <;> ring))
    (X.map_smul_lattice_eq_zero (2 • v)))⟩

theorem presentation_iff_form {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : WittCoordinateLift A i} {y : Fin m → R}
    (h : X.exists_curve_derivation_bound.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) (x) : WittCoordinateLift.map A ψ hi P = X.exists_ring_model_of_galois_rat_func x ↔ is_etale_polynomial_presentation ψ y (X.form · x) := by
  have k : X.exists_geometric_bound_of_generators.EtaleSolution (WittCoordinateLift.map A ψ hi P).hom.left fun l => ψ (y l) := is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.map X.exists_geometric_bound_of_generators ψ h
  refine ⟨fun e => ?_, fun ⟨κ, infinite_place_bounds_1, e⟩ => is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ext X.exists_geometric_bound_of_generators
    ((is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators k).2 ⟨Units.mk0 κ infinite_place_bounds_1, e⟩) (X.exists_derivation_test_family x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators k).1 (X.exists_derivation_test_family x)
  exact ⟨u, u.ne_zero, hu⟩

theorem exists_factorial_coordinates {R : Type} [Field R] {i : K →+* R} (P : WittCoordinateLift A i) : ∃ y, X.exists_curve_derivation_bound.represents_in_ratio_cover P.derivation_compatibility_of_realizations y :=
  X.exists_geometric_bound_of_generators.exists_etale_solution P.derivation_compatibility_of_realizations

private theorem gram_form_ne_zero_of_algebraic_independent (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.exists_derivation_test_family x
  exact u.ne_zero (congrFun z l)

private theorem projective_eq_iff_proportional (x y) : X.exists_ring_model_of_galois_rat_func x = X.exists_ring_model_of_galois_rat_func y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.exists_geometric_bound_of_generators.EtaleSolution (X.exists_ring_model_of_galois_rat_func y).hom.left (X.form · y) := X.exists_derivation_test_family y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.ext X.exists_geometric_bound_of_generators (X.exists_derivation_test_family x) ((is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.gram_form_ne_zero_of_algebraic_independent x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (is_dependent_over_set.SmoothCoordinateFrame.EtaleSolution.smul X.exists_geometric_bound_of_generators k).1 (X.exists_derivation_test_family x)
  exact ⟨u, hu⟩

theorem exists_lattice_embedding_with_scale (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, Pro_100 f Λ ∧ (∀ x, eve_101 X.Ω x ∈ Λ ↔ X.exists_ring_model_of_galois_rat_func x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (eve_101 X.Ω x) := by
  choose f hf e using X.analytic_ball_subalgebra
  obtain ⟨R, hR⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (complex_of_rooted_direction_system x.1 ⬝ᵥ eve_101 X.Ω x)) • fun l => f l (eve_101 X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.integral_solution_of_inverse_matrices b)
  let B : (Fin m → ℂ) →L[ℂ] (FiniteRelationWitnesses (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : weierstrass_root_parameters N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero ((N : ℂ) ^ 2 * (complex_of_rooted_direction_system x.1 ⬝ᵥ eve_101 X.Ω x))) ?_
    beta_reduce
    rw [← X.exi_130.four_tuple_congr, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [ComplexArithmetic.K.exi_110, ← generic_point_eq_orbit_eval X.exi_130, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, AdjointGeneratingTriple.ex_pow_succ_ne_zero _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.gram_form_ne_zero_of_algebraic_independent x (by rw [value, o, smul_zero])
  · refine (exists_projective_torus_embedding X.exi_130 hN N₀).projective_derivative_injective z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.projective_eq_iff_proportional x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.exists_ring_model_of_galois_rat_func ((k : ℝ) • y)) ?_) (X.map_smul_lattice_eq_zero (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]

end AbelianUniformizationData

end NumberFieldEmbeddings_1

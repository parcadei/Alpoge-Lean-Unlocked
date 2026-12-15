import P.HomogeneousEliminationData_M21129

set_option autoImplicit false
noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace RationalMatrixApproximation
variable {n N d : ℕ} {J : Type} {G₀ G : J → GeneratedDegreeBound N} {g g' : transform_compatible N} {x : E N}
theorem self_pairing_nonzero (h : x ≠ 0) : matrix_family_bilinear_form x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem valuation_bound_polynomial_eval (x : E N) : proj_comp_smul_add x = (matrix_family_bilinear_form x x)⁻¹ • vecMulVec x (star x) := Matrix.ext fun i j => by simp [proj_comp_smul_add, vecMulVec_apply, div_eq_inv_mul]
theorem arithmeticAction_1 (h : x ≠ 0) (h' : g *ᵥ x ≠ 0) : (g * proj_comp_smul_add x * gᴴ).trace ≠ 0 ∧ (g * proj_comp_smul_add x * gᴴ).trace⁻¹ • (g * proj_comp_smul_add x * gᴴ) = proj_comp_smul_add (g *ᵥ x) := by
  rw [valuation_bound_polynomial_eval x, valuation_bound_polynomial_eval, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_smul, trace_vecMulVec, dotProduct_comm, smul_smul, smul_eq_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (inv_ne_zero (self_pairing_nonzero h)), one_mul]
  exact ⟨mul_ne_zero (inv_ne_zero (self_pairing_nonzero h)) (self_pairing_nonzero h'), rfl⟩
theorem nz (e : ∀ x, g' *ᵥ g *ᵥ x = x) (h : x ≠ 0) : g *ᵥ x ≠ 0 := fun z => h (by rw [← e x, z, mulVec_zero])
theorem exists_map_of_cone_preserving {M₀ M : Type} [TopologicalSpace M₀] [TopologicalSpace M] {ε₀ : M₀ → transform_compatible N} {ε : M → transform_compatible N} (h₀ : generated_transform_condition G₀ ε₀) (h : generated_transform_condition G ε) (e : ∀ x, g' *ᵥ g *ᵥ x = x)
    (c : ∀ x ∈ con_100 G₀, g *ᵥ x ∈ con_100 G) : ∃ φ : M₀ → M, Continuous φ ∧ ∀ m, ∀ x ≠ 0, proj_comp_smul_add x = ε₀ m → proj_comp_smul_add (g *ᵥ x) = ε (φ m) := by
  choose x m p using fun m => h₀.2.le ⟨m, rfl⟩
  choose φ q using fun i => h.2.ge ⟨_, c _ (m i), rfl⟩
  have a := fun i => arithmeticAction_1 (m i).1 (nz e (m i).1)
  simp only [p, ← q] at a
  have k : Continuous fun i => g * ε₀ i * gᴴ := (continuous_const.matrix_mul h₀.1.continuous).matrix_mul continuous_const
  exact ⟨φ, h.1.continuous_iff.2 (((k.matrix_trace.inv₀ fun i => (a i).1).smul k).congr fun i => (a i).2), fun i y o w => by rw [← (arithmeticAction_1 o (nz e o)).2, w, (a i).2]⟩
theorem period_matrix_dot_product {p : E n → E N} {y : E n} (h : parametrized_analytic_family_condition p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1
theorem scalar_eq_zero_of_tangent_relation (e : ∀ x, g' *ᵥ g *ᵥ x = x) {p : E n → E N} {y : E n} (h : parametrized_analytic_family_condition p y) : parametrized_analytic_family_condition (fun y => g *ᵥ p y) y := by
  let L := LinearMap.toContinuousLinearMap g.mulVecLin
  refine ⟨(L.analyticAt _).comp h.1, fun a w z => h.2 a w (not_not.1 fun o => nz e o ?_)⟩
  rw [show fderiv ℂ (fun y => g *ᵥ p y) y = _ from (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv] at z
  rw [mulVec_add, mulVec_smul]
  exact z
theorem up (t : analytic_regularity_condition_7) {Z : CompactChartedSpace n} {ε : Z.M → transform_compatible N} (h : HomogeneousMetricData d G Z ε) (c : AnalyticLocalSection n Z.M) (p : E n → E N) (x : Z.M) : HomogeneousEliminationData G ε c p x ↔ analytic_local_section_condition ε c p x :=
  ⟨fun a => ((t n N d J _ G ε c c p p x).1 a).1, fun a => ((h.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds x) x (mem_chart_source _ x)).elim fun p' b =>
    ((t n N d J _ G ε c _ p p' x).2 a ((t n N d J _ G ε _ c p' p x).1 b).1).1 h.form b⟩
end RationalMatrixApproximation
open RationalMatrixApproximation
theorem analytic_regularity_implication : analytic_regularity_condition_7 → chart_compatibility_of_local_smoothness → homogeneous_elimination_change_of_coordinates := fun t cl n N d J G₀ G Z₀ Z ε₀ ε g h₀ h dg c => by
  have e : ∀ x, g⁻¹ *ᵥ g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ dg.isUnit, one_mulVec]
  have e' : ∀ x, g *ᵥ g⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ dg.isUnit, one_mulVec]
  obtain ⟨φ, a, b⟩ := exists_map_of_cone_preserving h₀.lines h.lines e fun x => (c x).1
  obtain ⟨ψ, a', b'⟩ := exists_map_of_cone_preserving h.lines h₀.lines e' fun x m => (c _).2 ((e' x).symm ▸ m)
  let Φ : Z₀.M ≃ₜ Z.M := ⟨⟨φ, ψ, fun m => (h₀.lines.2.le ⟨m, rfl⟩).elim fun x w => h₀.lines.1.injective (by rw [← b' _ _ (nz e w.1.1) (b m x w.1.1 w.2), e, w.2]),
    fun m => (h.lines.2.le ⟨m, rfl⟩).elim fun x w => h.lines.1.injective (by rw [← b _ _ (nz e' w.1.1) (b' m x w.1.1 w.2), e', w.2])⟩, a, a'⟩
  have k : ∀ (c : AnalyticLocalSection n Z.M) p x, HomogeneousEliminationData G₀ ε₀ (adjoin_generator_comparison Φ c) p x ↔ HomogeneousEliminationData G ε c (fun y => g *ᵥ p y) (Φ x) := fun c p x => by
    rw [up t h₀, up t h]
    refine ⟨fun w => ⟨w.1.2, w.2.mono fun y u => ⟨scalar_eq_zero_of_tangent_relation e u.1, (b _ _ (period_matrix_dot_product u.1) u.2).trans (congrArg ε (Φ.apply_symm_apply _))⟩⟩, fun w => ⟨⟨trivial, w.1⟩, w.2.mono fun y u => ?_⟩⟩
    have := And.intro (scalar_eq_zero_of_tangent_relation e' u.1) (b' _ _ (period_matrix_dot_product u.1) u.2)
    simp only [e] at this
    exact this
  have l : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ↔ differentiable_chart_transitions (adjoin_generator_comparison Φ c) := fun c => by
    rw [h.integral_of_derivation_valuation_bounds, h₀.integral_of_derivation_valuation_bounds]
    refine ⟨fun w x m => (w _ m.2).elim fun p u => ⟨fun y => g⁻¹ *ᵥ p y, (k c _ x).2 (by simp only [e']; exact u)⟩, fun w x m => ?_⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact (w x ⟨trivial, m⟩).elim fun p u => ⟨_, (k c p x).1 u⟩
  refine ⟨Φ, fun z => (l _).1 (Z.integral_of_derivation_valuation_bounds z), cl n N d J G₀ G Z₀ Z ε₀ ε Φ g h₀ h fun x => ?_, fun c => ⟨l c, k c⟩⟩
  have m := mem_chart_source (E n) (Φ x)
  have o := (l _).1 (Z.integral_of_derivation_valuation_bounds (Φ x))
  obtain ⟨p, u⟩ := (h₀.integral_of_derivation_valuation_bounds _).1 o x ⟨trivial, m⟩
  refine ⟨_, _, p, _, o, Z.integral_of_derivation_valuation_bounds _, u, (k _ p x).1 u, self_pairing_nonzero (nz e (period_matrix_dot_product u.2.self_of_nhds.1)),
    (eventually_eventually_nhds.2 ((chartAt (E n) (Φ x)).eventually_right_inverse' m)).mono fun y w => contDiffAt_id.congr_of_eventuallyEq (w.mono fun z w => ?_)⟩
  exact (congrArg _ (Φ.apply_symm_apply _)).trans w
end ProjectiveVarieties_1.centralizes_rational_vector

import P.EvalNeZeroIffEventually_M46436
import P.ExistsBalancingAutomorphism_M31208

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem has_deriv_at_line_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem eventually_symmetric_mem_domain {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : ∀ᶠ T' : WittCoordinateLift (g + r) in 𝓝 T, T'.IsSymm → T' ∈ theta_coordinate_value_pow_four_transform g r := by
  have hc : Continuous fun z : WittCoordinateLift (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((local_component_lifting z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((local_component_lifting T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem tendsto_symmetric_perturbation {T Δ : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[theta_coordinate_value_pow_four_transform g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (eventually_symmetric_mem_domain hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev analytic_index (G : ℕ) := Fin G → Fin G → ℂ
theorem fderiv_matrix_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → analytic_index G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem is_symm_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → analytic_index G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, fderiv_matrix_apply h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem analytic_at_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → WittCoordinateLift G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem symmetric_of_lie_compatibility (l : ComplexMatrixIdentities) {𝔩 : Lie (g + r)} {T Δ : WittCoordinateLift (g + r)} (h : lie_subspace_compatible 𝔩 T) (hΔ : Δ ∈ eval_eq_sum_of_degree_cover 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.admissible_continuity g r 𝔩 T h
  obtain ⟨def_101, -, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 matrix_criterion_of_valuation_reduction).2 Δ).1 (by rwa [parameter_product_le_1])
  exact is_symm_fderiv (analytic_at_of_entries fun i j => c.ana_103 i j 0 matrix_criterion_of_valuation_reduction).differentiableAt
    (Filter.mem_of_superset (def_101.mem_nhds matrix_criterion_of_valuation_reduction) fun s hs => (cubic_threshold_le ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 T).1.1) y
theorem analytic_at_matrix_transform (evr_100 : vector_submodule_of_matrix) (M : ℕ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (k : is_admissible_complex_matrix g r M) :
    AnalyticAt ℂ (fun T' : analytic_index (g + r) => co M (Matrix.of T') k) T := ((evr_100 g r).1 T hT).2.2.1 _
theorem analytic_at_frame_coordinate (evr_100 : vector_submodule_of_matrix) {M : ℕ} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {c₀ : is_admissible_complex_matrix g r M} (h0 : co M T c₀ ≠ 0) (k : is_admissible_complex_matrix g r M) :
    AnalyticAt ℂ (fun T' : analytic_index (g + r) => F.exists_intermediate_field_with_indep_generators (co M) c₀ (Matrix.of T') k) T := (analytic_at_matrix_transform evr_100 M hT k).div (analytic_at_matrix_transform evr_100 M hT c₀) h0
theorem exists_linear_map_of_nonzero_coordinate (evr_100 : vector_submodule_of_matrix) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {T : WittCoordinateLift (g + r)}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {c₀ : is_admissible_complex_matrix g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : WittCoordinateLift (g + r) →ₗ[ℂ] is_admissible_complex_matrix g r M → ℂ,
    (∀ Δ, differentiable_on_fderiv_apply (F.exists_intermediate_field_with_indep_generators (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : WittCoordinateLift (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : analytic_index (g + r) => F.exists_intermediate_field_with_indep_generators (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (has_deriv_at_line_zero (analytic_at_frame_coordinate evr_100 hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => has_deriv_at_line_zero (analytic_at_matrix_transform evr_100 M hT k).differentiableAt Δ
  refine combine_algebra_blocks.scalar_eq_zero_of_tangent_relation T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := has_deriv_at_line_zero (analytic_at_frame_coordinate evr_100 hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : analytic_index (g + r) => F.exists_intermediate_field_with_indep_generators (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def witt_coordinate_inclusion (g r : ℕ) : WittCoordinateLift r →ₗ[ℂ] WittCoordinateLift (g + r) where
  toFun := idempotent_glue_mul g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_glue_mul]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [idempotent_glue_mul]
theorem idempotent_glue_mul_injective {S : WittCoordinateLift r} (h : idempotent_glue_mul g S = 0) : S = 0 := by
  ext i j
  simpa [idempotent_glue_mul] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def coordinate_lift_mul_vec {M : ℕ} (S : IteratedIdealBounds r ℚ) (k : is_admissible_complex_matrix g r M) : ℚ := exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1
theorem derivative_frame_direction (l : ComplexMatrixIdentities) (evr_100 : vector_submodule_of_matrix) {M : ℕ} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (c₀ : is_admissible_complex_matrix g r M) {S : IteratedIdealBounds r ℚ}
    (hS : S.IsSymm) (k : is_admissible_complex_matrix g r M) : differentiable_on_fderiv_apply (F.exists_intermediate_field_with_indep_generators (co M) c₀) T (idempotent_glue_mul g ((Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S))) k =
      ((coordinate_lift_mul_vec S k - coordinate_lift_mul_vec S c₀ : ℚ) : ℂ) * F.exists_intermediate_field_with_indep_generators (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • idempotent_glue_mul g ((Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S))) k = co M T k * cexp (coordinate_lift_mul_vec S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := elliptic_parameter_and_semisimple l hT (S := t • (Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (exi_110 k.1 j : ℂ)) ⬝ᵥ exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S) *ᵥ (fun j => (exi_110 k.1 j : ℂ)) = coordinate_lift_mul_vec S k := by
        simp [coordinate_lift_mul_vec, exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, dotProduct, mulVec]
      rw [show t • idempotent_glue_mul g ((Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S)) = idempotent_glue_mul g _ from ((witt_coordinate_inclusion g r).map_smul t _).symm,
        (((evr_100 g r).1 _ c1).2.2.2 M k).1, (((evr_100 g r).1 _ hT).2.2.2 M k).1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, add_mulVec, dotProduct_add,
        add_div, ex_add_2, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T + t • idempotent_glue_mul g ((Real.pi * I : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (exists_positive_trace_ratio S))) k) =
      fun t => F.exists_intermediate_field_with_indep_generators (co M) c₀ T k * cexp (((coordinate_lift_mul_vec S k - coordinate_lift_mul_vec S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.exists_intermediate_field_with_indep_generators, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [differentiable_on_fderiv_apply, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end is_admissible_matrix

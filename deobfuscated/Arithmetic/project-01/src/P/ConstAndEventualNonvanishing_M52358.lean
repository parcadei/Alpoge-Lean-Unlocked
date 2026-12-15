import P.WedgeDerivativePullbackSmul_M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem const_and_eventual_nonvanishing : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.const J D.ν ∧ SubspaceDivisorData.eval_ne_zero_iff_eventually J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, self_adjoint_lie_projection_option, h_mem_485, Φ, μ', mt, -, tr⟩ := o.matrix_index_family_2 σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, h_arg_12602, hi, rk⟩ := o.mv_polynomial_derivative_bound σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds self_adjoint_lie_projection_option, hi.isOpen.mem_nhds h_arg_12602] with t a b c
    have transfer_definable_iff_from_distinguished_model := (o.half_support_integral _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [Data_1.ν, Data_1.ν, (rk t c).1, (rk y h_arg_12602).1, o.SmoothMaps _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) transfer_definable_iff_from_distinguished_model (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.AnalyticParametrization_1 _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (h_mem_485 b)).2.2 i) transfer_definable_iff_from_distinguished_model (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (h_mem_485 b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨matrix_reduction_of_auxiliary_bounds, e⟩ := o.analytic_ball_bound_1 σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).compact_chart_density_gluing.1
    have v₁ := (D.K (G' y)).compact_chart_density_gluing.2.1
    have chart_linear_comp_eq_transition := fun x => ((o.period_function_space _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (chart_linear_comp_eq_transition x).le)
      (matrix_reduction_of_auxiliary_bounds.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (matrix_reduction_of_auxiliary_bounds.ae_eq_iff_eq _ continuous_zero).1 e1
    have spe_100 : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (chart_linear_comp_eq_transition x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [spe_100] at t
    exact (o.rational_matrix_subspace_power_bounds σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end ProjectiveVarieties_1.centralizes_rational_vector

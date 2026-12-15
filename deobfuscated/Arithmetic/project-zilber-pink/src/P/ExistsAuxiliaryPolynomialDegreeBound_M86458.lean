import P.FinitelyGeneratedRelAlgClosedBase_M71941
import P.DirectionalDerivativeComp_M95539
import P.EigenvalueValuationEqOfIntegralLeftMul_M54052
import P.NormTorusMapApply_M99163

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.Q
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

theorem cont_diff_at_transition : analytic_derivative_criterion := fun _ _ f D ho hf => continuous_on_ball_of_separating_family f D ho hf

theorem absolute_value_condition_of_chordal : absolute_value_condition_2 := by
  intro d ι _ K P hP
  obtain ⟨Q, h, h0, h1, h2⟩ := exists_common_leading_coefficient_multiple (K := K) P hP
  exact ⟨⟨Q, h, h0, fun j => (h2 j).1, fun j => let ⟨u, v, _, _, e⟩ := (h2 j).2.2.2; ⟨u, v, e⟩⟩, h1,
    fun j => (h2 j).2⟩

theorem local_test_mul_left : analytic_continuity_condition_29 := fun _ _ _ _ K a ha =>
  ⟨analytic_function_subring K a, fun _ => Iff.rfl, fun _ h => residue_condition_constant h, coordinate_mem_analytic_subring, fun _ h =>
    ⟨partial_derivative_mem_analytic_subring ha h, inv_mem_rational_points h, eventually_zero_of_analytic_vanishing ha h, derivation_apply_eq_fderiv ha h⟩⟩

theorem regular_function_field_self : analytic_growth_of_continuity := fun _ _ _ _ _ _ _ ω ha h => exists_locally_independent_family ha ω h

theorem mem_analytic_subring_top_iff {d : Type} [Fintype d] {a : d → ℂ} {ψ : (d → ℂ) → ℂ} :
    ψ ∈ analytic_function_subring ⊤ a ↔ AnalyticAt ℂ ψ a ∧ ∃ D ∈ 𝓝 a, analytic_on_domain D ψ :=
  and_congr_right fun _ => ⟨fun ⟨P, h0, _, h⟩ => ⟨_, h, P, h0, fun _ k => k⟩,
    fun ⟨_, hD, P, h0, h⟩ => ⟨P, h0, fun _ _ => trivial, mem_of_superset hD h⟩⟩

theorem exists_auxiliary_polynomial_degree_bound : witt_subring_of_continuity := fun _ _ _ _ _ _ _ ha hξ hC _ h1 h2 h3 => analytic_germ_derivative_criterion ha hξ hC (mem_analytic_subring_top_iff.2 ⟨h1, h2⟩) h3

theorem linear_combination_zero_iff_derivative_zero {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    {w : d → ℂ} (h : (c w).det ≠ 0) (z : d → ℂ) : ∑ i, z i • exists_integral_adjoint_separator c i w = 0 ↔ matrix_directional_derivative ℂ c w z = 0 := by
  have e : ∑ i, z i • exists_integral_adjoint_separator c i w = matrix_directional_derivative ℂ c w z * (c w)⁻¹ := by
    simp only [exists_integral_adjoint_separator, ← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    ext p q
    rw [Matrix.sum_apply]
    exact (apply_eq_sum_single (fderiv ℂ (fun y => c y p q) w) z).symm
  rw [e]
  refine ⟨fun k => ?_, fun k => by rw [k, Matrix.zero_mul]⟩
  rw [← nonsing_inv_mul_cancel_right (c w) (matrix_directional_derivative ℂ c w z) h.isUnit, k, Matrix.zero_mul]

theorem matrix_condition_of_eq_one : continuous_measure_condition_8 := by
  intro u1 _ _ d n ι _ _ _ _ K a c D s μ ha hK hc h0 hr hμ hD ψ h1 h2 h3
  refine fixed_vector_infinite_order_condition ha D hK (exists_integral_adjoint_separator c) s μ hr hμ (fun j => (linear_combination_zero_iff_derivative_zero c h0 _).2 (hD j)) (mem_analytic_subring_top_iff.2 ⟨h1, h2⟩) ?_
  filter_upwards [h3, (((u1 ℂ _ {a}).2.2 n c hc).1 a rfl).continuousAt.eventually_ne h0] with w shifted_commutator_sandwich_eq_zero mul_106 z hz
  exact shifted_commutator_sandwich_eq_zero z ((linear_combination_zero_iff_derivative_zero c mul_106 z).1 hz)

theorem local_analytic_condition_holds : local_analytic_condition_3 := by
  intro _ _ _ analytic_condition d n _ _ _ _ c D a s μ ho hc ha ana_103 h0 hN hr hμ hD
  obtain ⟨evr_100, blm_100, -⟩ := analytic_condition d n c D ho ana_103 h0
  have mem : ∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a) := by
    intro w hw j
    refine mem_submodule_of_annihilator_vanishes _ _ fun ν hν => ?_
    have := analytic_dependence_of_dual_relations (exists_integral_adjoint_separator c) s μ (fun l i => by
      simp only [linear_functional_matrix_eq_sum l (exists_integral_adjoint_separator c i _)]
      exact analytic_subring_sum _ fun p => analytic_subring_sum _ fun q => mul_mem_analytic_subring (mem_analytic_subring_top_iff.2 ⟨evr_100 i p q a ha, hN i p q⟩) (residue_condition_constant trivial))
      (mem_of_superset (ho.mem_nhds ha) fun y hy l i => ⟨(analytic_linear_map_matrix l fun p q => evr_100 i p q y hy).differentiableAt,
        fun k => by
          rw [fderiv_matrix_linear_form l fun p q => (evr_100 k p q y hy).differentiableAt,
            fderiv_matrix_linear_form l fun p q => (evr_100 i p q y hy).differentiableAt, ← map_sub, blm_100 y hy]⟩) hr hμ
      (fun ψ h1 h2 => hD ψ (mem_analytic_subring_top_iff.1 h1).1 (mem_analytic_subring_top_iff.1 h1).2 (by
        filter_upwards [h2, ho.mem_nhds ha] with y shifted_commutator_sandwich_eq_zero mul_106 z hz
        exact shifted_commutator_sandwich_eq_zero z ((linear_combination_zero_iff_derivative_zero c (h0 y mul_106) z).2 hz))) ν fun i => hν _ (Submodule.subset_span ⟨i, rfl⟩)
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => ν (exists_integral_adjoint_separator c j y))
      (fun y hy => analytic_linear_map_matrix ν fun p q => evr_100 j p q y hy) hc ha (this.mono fun y k => k j) hw
  refine ⟨?_, mem⟩
  have mollify_support_and_fderiv : ∀ j z, matrix_directional_derivative ℂ (exists_integral_adjoint_separator c j) a z ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a) := fun j z =>
    directional_derivative_mem_subspace _ (fun p q => (evr_100 j p q a ha).differentiableAt) 0
      (mem_of_superset (ho.mem_nhds ha) fun y hy => by simpa using mem y hy j) z
  have k : ∀ x : Matrix n n ℂ, (∀ j, x * exists_integral_adjoint_separator c j a - exists_integral_adjoint_separator c j a * x ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)) →
      ∀ y ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a),
        x * y - y * x ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a) := fun x h =>
    show Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a) ≤ Submodule.comap
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)) from
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  refine fun x hx => k x fun j => ?_
  have := neg_mem (k (exists_integral_adjoint_separator c j a) (fun i => blm_100 a ha j i ▸ sub_mem (mollify_support_and_fderiv _ _) (mollify_support_and_fderiv _ _)) x hx)
  rwa [neg_sub] at this

end is_admissible_matrix.holds_for_admissible_forms.Q

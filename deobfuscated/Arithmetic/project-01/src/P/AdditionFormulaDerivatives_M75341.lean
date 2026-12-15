import P.WedgeDerivativePullbackSmul_M39739
import P.TrdegOfIndependentCoordinatePolynomial_M23399
import P.ContDiffAtSmulFderivApply_M93986
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace AnalyticExtension_4
variable {m n N : ℕ} {J : Type}

theorem addition_formula_derivatives {p₁ : E n → E N} (Y₁ : E n → E N) {τ : E m → E n} {s : E m → ℂ} {q : E m → E N} {y : E m} (t : E m) (V : E N)
    (i : parametrized_analytic_family_condition p₁ (τ y)) (h_loc_17664 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p₁ (τ z)) :
    eval_and_directional_vanish_of_mem_span p₁ (fun _ => (s y)⁻¹ • V - Y₁ (τ y)) (τ y) =
      eval_and_directional_vanish_of_mem_span p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) - fderiv ℝ τ y (-t) + -eval_and_directional_vanish_of_mem_span p₁ Y₁ (τ y) := by
  have d2 := as.differentiableAt.hasFDerivAt.fun_smul
    (i.1.differentiableAt.hasFDerivAt.comp y h_loc_17664.differentiableAt.hasFDerivAt)
  have d : fderiv ℂ q y t = s y • fderiv ℂ p₁ (τ y) (fderiv ℂ τ y t) + fderiv ℂ s y t • p₁ (τ y) :=
    congrArg (· t) (d2.congr_of_eventuallyEq (e.mono fun _ h => h.2)).fderiv
  have s0 := e.self_of_nhds.1
  have r : fderiv ℝ τ y (-t) = fderiv ℂ τ y (-t) :=
    congrArg (· (-t)) (h_loc_17664.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [r]
  refine (first_variable_not_mem_ideal.exists_product_coeff_of_bounded_degree i _ _).2 fun u => ?_
  have h1 := (first_variable_not_mem_ideal.exists_product_coeff_of_bounded_degree i (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) _).1 rfl u
  have h2 := (first_variable_not_mem_ideal.exists_product_coeff_of_bounded_degree i Y₁ _).1 rfl u
  have h3 := first_variable_not_mem_ideal.orthogonal_projection_self_eq_zero (first_variable_not_mem_ideal.bilinear_self_pos (first_variable_not_mem_ideal.nz i)).ne' (fderiv ℂ p₁ (τ y) u)
  generalize eval_and_directional_vanish_of_mem_span p₁ (fun _ => (s y)⁻¹ • (V - fderiv ℂ q y t)) (τ y) = a at h1 ⊢
  generalize eval_and_directional_vanish_of_mem_span p₁ Y₁ (τ y) = b at h2 ⊢
  have e1 : (s y)⁻¹ • V - Y₁ (τ y) - fderiv ℂ p₁ (τ y) (a - fderiv ℂ τ y (-t) + -b) =
      ((s y)⁻¹ • (V - fderiv ℂ q y t) - fderiv ℂ p₁ (τ y) a) + ((-1 : ℂ) • (Y₁ (τ y) - fderiv ℂ p₁ (τ y) b) +
        ((s y)⁻¹ * fderiv ℂ s y t) • p₁ (τ y)) := by
    rw [d]
    simp only [map_add, map_sub, map_neg, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, neg_smul]
    abel
  change first_variable_not_mem_ideal.OrthogonalTripotentDecomposition (p₁ (τ y)) (p₁ (τ y)) (fderiv ℂ p₁ (τ y) u) _ = 0 at h1 h2 ⊢
  rw [e1, map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem exists_spanning_field_generators {G ξ : J → GeneratedDegreeBound N} {p Y : E n → E N} {y : E n} (i : parametrized_analytic_family_condition p y) (c : p y ∈ con_100 G)
    (sp : ∀ w, bounded_relation_complexity_comp G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u)
    (e : ∀ j, bounded_relation_complexity_comp G (p y) (Y y) j + eval (p y) (ξ j) = 0) : generated_degree_pair_condition G ξ (p y) (Y y - fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y)) := by
  refine ⟨c, fun j => ?_, fun w h => ?_⟩
  · have h := congrFun ((sp (fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y))).2 ⟨0, _, by rw [zero_smul, zero_add]⟩) j
    have e := e j
    simp only [bounded_relation_complexity_comp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at h e ⊢
    rw [h, sub_zero, e]
  · obtain ⟨a, u, rfl⟩ := (sp w).1 h
    have h := first_variable_not_mem_ideal.exi_104 one_ne_zero c.1 (Y y - fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y)) (fderiv ℂ p y u) 0 a
    rw [one_smul, one_smul, one_smul, zero_smul, add_zero, add_comm] at h
    exact h.trans ((first_variable_not_mem_ideal.exists_product_coeff_of_bounded_degree i Y _).1 rfl u)

theorem value_direct_sum_ge_log_card {k N' : ℕ} {Ψ : E N' × E k → E N} {p : E m → E N'} {y : E m} {b : E k} (a : AnalyticAt ℂ Ψ (p y, b))
    (ap : AnalyticAt ℂ p y) (Y : E N') (v : E k) (t : E m) : fderiv ℂ Ψ (p y, b) (Y - fderiv ℂ p y t, v) =
      fderiv ℂ Ψ (p y, b) (Y, v) - fderiv ℂ (fun z => Ψ (p z, b)) y t := by
  have d : HasFDerivAt (fun z => Ψ (p z, b)) _ y := HasFDerivAt.comp y (g := Ψ) (f := fun z => (p z, b))
    a.differentiableAt.hasFDerivAt (ap.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const b y))
  rw [d.fderiv, ContinuousLinearMap.comp_apply, ← map_sub]
  congr 1
  simp

end AnalyticExtension_4

open AnalyticExtension_4 in
theorem analytic_diff_of_finite_and_diff : AnalyticContinuityHypotheses → push_and_fderiv_rescaling → uniform_chart_witness_existence → log_deriv_pullback_differential_condition_1 := by
  intro o pa valuation_bound_polynomial_eval σ J J' _ _ p U G G' P hc G₁ g f₁ integral_projection_criterion hg y self_adjoint_projection_unit Z ε X ε₁ ψ v μ ν pj h_arg_7986 mp h_loc_12373 hμ hν
  obtain ⟨w, hw⟩ := valuation_bound_polynomial_eval σ J J' p U G G' P hc G₁ g f₁ integral_projection_criterion hg y self_adjoint_projection_unit Z ε X ε₁ ψ v μ ν pj h_arg_7986 mp h_loc_12373 hμ hν
  have pa := pa σ J J' p U G G' P hc G₁ g f₁ integral_projection_criterion hg y self_adjoint_projection_unit
  refine ⟨((o.box_residue.1 _ _ _ _ _ _ X ε₁ h_arg_7986).2.2 ν hν).1, w, fun z => ?_⟩
  obtain ⟨c, p₀, Y, hY⟩ : ∃ (c : AnalyticLocalSection (σ.r * σ.n) Z.M), ∃ p₀ Y, Loc (G' y) (has_deriv_at_matrix_subst σ.d' G' y v) ε c p₀ Y z := by
    obtain ⟨p₀, hp⟩ := (pj.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds z) z (mem_chart_source _ z)
    exact ⟨_, p₀, hμ.2.1 _ p₀ z (Z.integral_of_derivation_valuation_bounds z) hp⟩
  refine ⟨c, _, hμ.2.2 c p₀ Y z hY, fun i => ?_⟩
  obtain ⟨c', p₁, Y₁, h_loc_480⟩ : ∃ (c' : AnalyticLocalSection σ.n X.M), ∃ p₁ Y₁, Loc (G₁ y) (has_deriv_at_matrix_subst σ.d G₁ y v) ε₁ c' p₁ Y₁ (ψ i z) := by
    obtain ⟨p₁, hp⟩ := (h_arg_7986.integral_of_derivation_valuation_bounds _).1 (X.integral_of_derivation_valuation_bounds (ψ i z)) _ (mem_chart_source _ _)
    exact ⟨_, p₁, hν.2.1 _ p₁ _ (X.integral_of_derivation_valuation_bounds _) hp⟩
  refine ⟨c', _, hν.2.2 c' p₁ Y₁ _ h_loc_480, ?_⟩
  have hp := hY.2.1
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) ((P y).h β) ≠ 0 :=
    ((hc.patch y self_adjoint_projection_unit).homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) (p₀ (c z)) ((o.PolynomialReduction_3 _ _ _ _).1.2 h0.2.1)).1
  have h_lt_532 : exists_summable_local_majorant (ψ i) c c' (c z) = c' (ψ i z) := congrArg (fun x => c' (ψ i x)) (c.left_inv hp.1)
  have matrix_reduction_of_auxiliary_bounds : Tendsto (fun y' => ψ i (c.symm y')) (𝓝 (c z)) (𝓝 (ψ i z)) :=
    (h_loc_12373 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
  have card_ne_of_card_eq_succ : ContinuousAt (exists_summable_local_majorant (ψ i) c c') (c z) := by
    rw [ContinuousAt, h_lt_532]
    exact (c'.continuousAt h_loc_480.2.1.1).tendsto.comp matrix_reduction_of_auxiliary_bounds
  have common_divisor_coordinates : ∀ᶠ y' in 𝓝 (c z), eval (p₀ y') ((P y).h β) ≠ 0 :=
    (ContinuousAt.comp (g := fun x => eval x ((P y).h β)) (MvPolynomial.continuous_eval _).continuousAt
      h0.1.1.continuousAt).eventually_ne hβ
  have e1 := matrix_reduction_of_auxiliary_bounds.eventually (AnalyticDerivative_2.exists_finite_valuation_neighborhood h_loc_480)
  have h_analytic_45 := pa _ h0.2.1 β i hβ
  have a0 : AnalyticAt ℂ (fun y' => (p₀ y', y)) (c z) := h0.1.1.prod analyticAt_const
  have matrix_relation_of_mem : AnalyticAt ℂ (fun y' => push P g β i (p₀ y', y)) (c z) :=
    AnalyticAt.comp (g := push P g β i) (f := fun y' => (p₀ y', y)) h_analytic_45.1 a0
  have im : parametrized_analytic_family_condition p₁ (exists_summable_local_majorant (ψ i) c c' (c z)) := by
    rw [h_lt_532]
    exact h_loc_480.2.1.2.self_of_nhds.1
  obtain ⟨h_loc_17664, s, as, eval_sum_smul_basis⟩ := (o.AnalyticContinuity_4 _ _ _ p₁ _ _ _ im matrix_relation_of_mem).1 card_ne_of_card_eq_succ h_analytic_45.2.1.1 (by
    filter_upwards [hp.2, common_divisor_coordinates, e1] with y' a b l
    have r := l.2.1.2.self_of_nhds.2.2.1
    rw [c'.left_inv l.2.1.1] at r
    exact (mp _ a.2.1 β _ i b a.2.2.1.symm).symm.trans r.symm)
  have coordinate_matrix : AnalyticAt ℂ (fun y' => fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v)) (c z) :=
    (ContDiffAt.clm_apply (n := ω) (AnalyticAt.comp (g := fderiv ℂ (push P g β i)) (f := fun y' => (p₀ y', y))
      h_analytic_45.1.fderiv a0).contDiffAt (hY.2.2.1.prod (analyticAt_const (v := v))).contDiffAt).analyticAt
  have coordinate_local_weight : AnalyticAt ℂ (fun y' => Y₁ (exists_summable_local_majorant (ψ i) c c' y')) (c z) :=
    AnalyticAt.comp (g := Y₁) (by rw [h_lt_532]; exact h_loc_480.2.2.1) h_loc_17664
  have integral_mem_local_ring : AnalyticAt ℂ (fun y' => (s y')⁻¹ • fderiv ℂ (push P g β i) (p₀ y', y) (Y y', v) -
      Y₁ (exists_summable_local_majorant (ψ i) c c' y')) (c z) := ((as.inv eval_sum_smul_basis.self_of_nhds.1).smul coordinate_matrix).sub coordinate_local_weight
  have weighted_projectors_mul_inverse := (o.AnalyticContinuity_4 _ _ _ p₁ _ _ _ im integral_mem_local_ring).2 h_loc_17664 (by
    filter_upwards [hp.2, common_divisor_coordinates, e1, eval_sum_smul_basis, hY.2.2.2] with y' a b l e r
    have t := ((pa _ a.2.1 β i b).2.2 v _ r).1
    rw [e.2] at t
    exact (l.2.1.2.self_of_nhds.2.2.2 _).1 (AnalyticDerivative_2.sum_eval_partial_derivatives h_arg_7986.form hν.1 e.1 l.2.2.2.self_of_nhds t))
  refine (weighted_projectors_mul_inverse.congr ?_).eventually_analyticAt.mono fun _ h => h.differentiableAt
  filter_upwards [hp.2, common_divisor_coordinates, e1, eval_sum_smul_basis.eventually_nhds, hY.2.2.2, h_loc_17664.eventually_analyticAt, as.eventually_analyticAt]
    with y' a b l e r h_loc_17664 as
  have t := hw (c.symm y') i (p₀ y') _ β c' p₁ (s y') a.2.2.1.symm (exists_spanning_field_generators a.1 a.2.1 a.2.2.2 r) b l.1 l.2.1 e.self_of_nhds.2
  rw [value_direct_sum_ge_log_card (pa _ a.2.1 β i b).1 a.1.1] at t
  refine (addition_formula_derivatives (τ := exists_summable_local_majorant (ψ i) c c') Y₁ (eval_and_directional_vanish_of_mem_span p₀ Y y') _ l.2.1.2.self_of_nhds.1 h_loc_17664 as e).trans ?_
  exact congrArg (fun u => u - fderiv ℝ (exists_summable_local_majorant (ψ i) c c') y' (-eval_and_directional_vanish_of_mem_span p₀ Y y') + -eval_and_directional_vanish_of_mem_span p₁ Y₁ (exists_summable_local_majorant (ψ i) c c' y')) t.symm

end ProjectiveVarieties_1.centralizes_rational_vector

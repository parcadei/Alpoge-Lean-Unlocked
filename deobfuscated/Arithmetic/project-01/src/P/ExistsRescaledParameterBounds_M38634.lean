import P.WedgeDerivativePullbackSmul_M39739
import P.TrdegOfIndependentCoordinatePolynomial_M23399
import P.ContDiffAtSmulFderivApply_M93986
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open SmoothHypersurfaces_1
namespace ProjectiveVarieties_1.centralizes_rational_vector.PolynomialFieldGenerators_1
variable {n N d : ℕ} {J : Type} {G ξ : J → GeneratedDegreeBound N}

theorem exists_spanning_field_generators (cl : analytic_section_differentiability_condition) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : generated_degree_pair_condition G ξ x η) (q' : generated_degree_pair_condition G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := AnalyticDerivative_2.sum_eval_partial_derivatives h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : bounded_relation_complexity_comp G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [bounded_relation_complexity_comp, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := first_variable_not_mem_ideal.exi_104 a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : analytic_pairing_at x u u = 0 := (congrArg (first_variable_not_mem_ideal.OrthogonalTripotentDecomposition x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (first_variable_not_mem_ideal.localized_indicator_weight_sub_eq q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem exists_rescaled_parameter_bounds (o : AnalyticContinuityHypotheses) {X : CompactChartedSpace n} {ε : X.M → transform_compatible N} {c c' : AnalyticLocalSection n X.M} {p p' : E n → E N} {z : X.M} (hc : differentiable_chart_transitions c) (hc' : differentiable_chart_transitions c')
    (q : HomogeneousEliminationData G ε c p z) (q' : HomogeneousEliminationData G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (h_loc_22890 : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    section_linearization c' (c' z) (toP c (c z) (eval_and_directional_vanish_of_mem_span p (fun _ => s⁻¹ • D) (c z))) = eval_and_directional_vanish_of_mem_span p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, le_one_sub_inv_mul, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.exists_minor_with_bounded_coordinates_1 n N 0 J _ G ε c c' p p' z).2 ((o.exists_minor_with_bounded_coordinates_1 n N 0 J _ G ε c c p p z).1 q).1 ((o.exists_minor_with_bounded_coordinates_1 n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (first_variable_not_mem_ideal.nz i) e
  have f := ((o.first_variable_not_mem_ideal n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (le_one_sub_inv_mul c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (trdeg_of_independent_coordinate_polynomials c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end ProjectiveVarieties_1.centralizes_rational_vector.PolynomialFieldGenerators_1

namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem analytic_diff_of_finite_analytic : AnalyticContinuityHypotheses → push_and_fderiv_rescaling → uniform_chart_witness_existence := by
  intro o pa σ J J' _ _ p U G G' P commuting_span_involution_bound G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P commuting_span_involution_bound G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : AnalyticLocalSection σ.n X.M) p₁ (s : ℂ), ε z = proj_comp_smul_add x →
      generated_degree_pair_condition (G' y) (has_deriv_at_matrix_subst σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → differentiable_chart_transitions c' → HomogeneousEliminationData (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → section_linearization c' (c' (ψ i z)) w =
        eval_and_directional_vanish_of_mem_span p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (eval_and_directional_vanish_of_mem_span q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.PolynomialReduction_3 _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' blm_100.1.1).1 (a1.symm.trans evr_100)
  obtain ⟨b, rfl⟩ := PolynomialFieldGenerators_1.exists_spanning_field_generators o.PolynomialReduction_3 i₀.form v₀.1 a0 a2 blm_100
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 def_100
  rw [iterate_ack_le_higher_ack] at e e'
  exact PolynomialFieldGenerators_1.exists_rescaled_parameter_bounds o le_one_sub_inv_mul par_102 iterate_two_pow_le_ack auxiliary_height_bound (left_ne_zero_of_smul (iterate_ack_le_higher_ack.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (polynomial_matrix_data_1.symm.trans_ne (A _ blm_100.1 β' i def_100).2.1.1)) (polynomial_matrix_data_1.symm.trans e) e'
end ProjectiveVarieties_1.centralizes_rational_vector

import P.TrdegOfIndependentCoordinatePolynomial_M90680
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.has_maximal_galois_displacement
variable {n r : ℕ}

theorem fderiv_block_component {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (weighted_sum_on_count_fibre z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => exists_congruent_lift_of_small_coordinates θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (weighted_sum_on_count_fibre z i) (Pi.single k a) else 0 := by
  have e : (fun z => exists_congruent_lift_of_small_coordinates θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ local_property_of_uniform_presentations ℝ i :=
    funext fun z => congrFun (weighted_fibre_sum_recovers_target (fun i => θ i (weighted_sum_on_count_fibre z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (local_property_of_uniform_presentations ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (local_property_of_uniform_presentations ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (weighted_sum_on_count_fibre z i) (weighted_sum_on_count_fibre (Pi.single _ a) i) = _
  rw [uncurry_single_apply]
  by_cases t : i = i' <;> simp [t]

@[reducible] def exists_uniform_bound_of_small_sq_integral (r : ℕ) (X : CompactChartedSpace n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (joint_weight_filtration_mk _ _).pow_mul_mem_of_span_mul_le.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem wedge_derivative_formula (X : CompactChartedSpace n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (chart_at_center_eq_self : ∀ y, joint_weight_filtration π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, differentiable_chart_transitions c ∧ y ∈ c.source ∧ local_matrix_coordinate_condition (local_section_transform_3 (fun y => norm_sq_mul_pow_le_sum_of_squares fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.wedge_derivative_formula (π y i)
  have h := joint_weight_filtration_mk π c
  refine ⟨mk π c, exists_congruent_lift_of_small_coordinates θ, integral_of_derivation_valuation_bounds chart_at_center_eq_self h hc, h.pow_mul_mem_of_span_mul_le.2 hm, (h.ev (h.pow_mul_mem_of_span_mul_le.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : local_section_transform_3 (fun y => norm_sq_mul_pow_le_sum_of_squares fun i => X.g (π y i)) (mk π c) (mk π c x) = norm_sq_mul_pow_le_sum_of_squares fun i => local_section_transform_3 X.g (c i) (c i (π x i)) := by
    unfold local_section_transform_3
    rw [(section_linearization_product chart_at_center_eq_self h hc hx).1, (mk π c).left_inv hx, pull_block_sum]
    exact congrArg norm_sq_mul_pow_le_sum_of_squares (funext fun i => by rw [(c i).left_inv (h.pow_mul_mem_of_span_mul_le.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨smooth_at_of_fibre_condition fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [exists_simple_lie_algebra_realization, dependent_pair_germ_bound, fderiv_block_component fun i => (q i).1, block_diagonal_entry_2]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem chart_at_center_eq_self (r : ℕ) (X : CompactChartedSpace n) (y : Fin r → X.M) :
    joint_weight_filtration (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (exists_uniform_bound_of_small_sq_integral r X) y) :=
  joint_weight_filtration_mk (.refl _) fun i => chartAt (E n) (y i)

def exists_uniform_valuation_bound_of_is_algebraic (r : ℕ) (X : CompactChartedSpace n) : CompactChartedSpace (r * n) :=
  letI := exists_uniform_bound_of_small_sq_integral r X
  { M := Fin r → X.M
    ch := exists_uniform_bound_of_small_sq_integral r X
    integral_of_derivation_valuation_bounds := fun y => integral_of_derivation_valuation_bounds (π := .refl _) (chart_at_center_eq_self r X) (chart_at_center_eq_self r X y) fun i => X.integral_of_derivation_valuation_bounds (y i)
    g := fun y => norm_sq_mul_pow_le_sum_of_squares fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => pos_def_block_sum fun _ => X.pos _
    wedge_derivative_formula := wedge_derivative_formula X (π := .refl _) (chart_at_center_eq_self r X) }
end ProjectiveVarieties_1.centralizes_rational_vector.has_maximal_galois_displacement

namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem polynomial_condition_of_normal_level : DifferentialHypotheses → analytic_extension_hypothesis_1 := fun _ _ r X =>
  ⟨has_maximal_galois_displacement.exists_uniform_valuation_bound_of_is_algebraic r X, .refl (Fin r → X.M), fun y => ⟨(has_maximal_galois_displacement.chart_at_center_eq_self r X y).1, (has_maximal_galois_displacement.chart_at_center_eq_self r X y).2⟩, fun y w => has_maximal_galois_displacement.transformation_factor_block_sum (fun i => X.g (y i)) w⟩
end ProjectiveVarieties_1.centralizes_rational_vector

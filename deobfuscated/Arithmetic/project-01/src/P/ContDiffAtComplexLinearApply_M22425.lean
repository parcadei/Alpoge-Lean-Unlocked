import P.ExistsColumnChoiceForDetProduct_M91874
import P.FderivBlockComponent_M01430
import P.PowerSeriesMapOfDerivations_M60898
import P.PolynomialExpressionBoundMapOfMonomial_M51961

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace nondegenerate_matrix_conditions
variable {n : ℕ} {Z X : CompactChartedSpace n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : AnalyticLocalSection n Z.M} {c' d' : AnalyticLocalSection n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : analytic_at_point f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem analytic_at_of_eventually_differentiable_1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : analytic_at_point f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem eventually_eq_of_chart_comp {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem place_subalgebra_1 (h : z ∈ c.source) : exists_column_choice_for_det_product ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem aeval_pi_1 (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem chart_at_center_eq_self (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.integral_of_derivation_valuation_bounds z, X.integral_of_derivation_valuation_bounds _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem eventually_eq_chart_transition (hc : z ∈ c.source) (hd : z ∈ d.source) : exists_column_choice_for_det_product ψ c c' =ᶠ[𝓝 (c z)] exists_column_choice_for_det_product ψ d c' ∘ (d ∘ c.symm) := by
  refine eventually_eq_of_chart_comp hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem chart_repr_eventually_eq_comp (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    exists_column_choice_for_det_product ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ exists_column_choice_for_det_product ψ c c' := by
  refine eventually_eq_of_chart_comp hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem chart_operator_admissible (C : DifferentialHypotheses) (hc : differentiable_chart_transitions c) (h : z ∈ c.source) : is_admissible_operator (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem homogeneous_relations_change_basis (C : DifferentialHypotheses) (hc : differentiable_chart_transitions c) (hd : differentiable_chart_transitions d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (exists_section_derivative_matrix (toP c (c z))).det = (exists_section_derivative_matrix (toP d (d z))).det * (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c d (c z))).det := by
  obtain ⟨a1, -, -, le_one_sub_inv_mul, -⟩ := C.D1 n Z
  obtain ⟨-, -, def_100, -, -, polynomial_matrix_data_1⟩ := le_one_sub_inv_mul c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(polynomial_matrix_data_1 hc hd).1, ?_⟩
  rw [def_100, ((C.period_function_space n).1 _ (chart_operator_admissible C hd h2)).2.2.1, Matrix.det_mul]

theorem cont_diff_at_transition (C : DifferentialHypotheses) {f : E n → E n} {y : E n} (h : analytic_at_point f y) :
    DifferentiableAt ℂ (fun y => (exists_section_derivative_matrix (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact ContinuousDifferential_1.differentiable_at_jacobian_det ((C.exists_preimage_of_mem_degree_zero _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem abs_val_form_le (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (exists_column_choice_for_det_product ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (exists_column_choice_for_det_product ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (exists_column_choice_for_det_product ψ c d') (c z) :=
    (hd'.comp (c z) (homogeneous_relations_change_basis C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (eventually_eq_chart_transition h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (exists_column_choice_for_det_product ψ c d' (c z)) := by
    rw [place_subalgebra_1 h.2.2.1]; exact (homogeneous_relations_change_basis C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (chart_repr_eventually_eq_comp hψ.1 h.2.2.1 p.2.2.2)

theorem integral_of_derivation_valuation_bounds (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) : analytic_at_point (exists_column_choice_for_det_product ψ c c') (c z) :=
  analytic_at_of_eventually_differentiable_1 h.2.2.1 ((aeval_pi_1 hψ.1 h).mono fun _ q => abs_val_form_le C hψ q)

theorem admissible_map_prod_det (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (z : Z.M) : is_admissible_operator (map_prod_det ψ z) := fun v => SmoothLocalCharts.polynomial_expression_bound_map_of_monomials (abs_val_form_le C hψ (chart_at_center_eq_self ψ z)) v

theorem algebraic_of_unique_normalization (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (exists_column_choice_for_det_product ψ d d') (d z) ∘L trdeg_of_independent_coordinate_polynomials c d (c z) = trdeg_of_independent_coordinate_polynomials c' d' (c' (ψ z)) ∘L fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (exists_column_choice_for_det_product ψ d d') (fderiv ℝ (exists_column_choice_for_det_product ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((abs_val_form_le C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (trdeg_of_independent_coordinate_polynomials c d (c z)) (c z) :=
    ((homogeneous_relations_change_basis C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (eventually_eq_chart_transition h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (trdeg_of_independent_coordinate_polynomials c' d' (c' (ψ z))) (exists_column_choice_for_det_product ψ c c' (c z)) := by
    rw [place_subalgebra_1 h.2.2.1]; exact ((homogeneous_relations_change_basis C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (exists_column_choice_for_det_product ψ c c') (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) (c z) := ((abs_val_form_le C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (chart_repr_eventually_eq_comp hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem to_point_chart_eq (h : z ∈ c.source) : toP c (c z) = trdeg_of_independent_coordinate_polynomials c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem addition_formula_derivatives (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) :
    map_prod_det ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z) := by
  rw [to_point_chart_eq h.2.2.1, to_point_chart_eq h.2.2.2]
  exact algebraic_of_unique_normalization C hψ h (chart_at_center_eq_self ψ z)

def normalized_coordinate_ratio (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : AnalyticLocalSection n Z.M) (c' : AnalyticLocalSection n X.M) (y : E n) : ℂ :=
  (exists_section_derivative_matrix (toP c' (exists_column_choice_for_det_product ψ c c' y))).det * F (c.symm y)

theorem chart_change_det (h : z ∈ c.source) : normalized_coordinate_ratio ψ F c c' (c z) = (exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * F z := by
  unfold normalized_coordinate_ratio
  rw [place_subalgebra_1 h, c.left_inv h]

theorem differentiable_at_normalization (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (normalized_coordinate_ratio ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (normalized_coordinate_ratio ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (homogeneous_relations_change_basis C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : analytic_at_point (d' ∘ c'.symm) (c' (ψ z)) := analytic_at_of_eventually_differentiable_1 h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (homogeneous_relations_change_basis C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (exists_section_derivative_matrix (fderiv ℝ (d' ∘ c'.symm) y)).det) (exists_column_choice_for_det_product ψ c c' (c z)) := by
    rw [place_subalgebra_1 h.2.2.1]; exact cont_diff_at_transition C h2
  refine (h1.mul (h3.comp (c z) (abs_val_form_le C hψ h))).congr_of_eventuallyEq (eventually_eq_of_chart_comp h.2.2.1 ?_)
  filter_upwards [aeval_pi_1 hψ.1 h, aeval_pi_1 hψ.1 p] with x q r
  show normalized_coordinate_ratio ψ F c c' (c x) = normalized_coordinate_ratio ψ F d d' (d (c.symm (c x))) * (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c' d' (exists_column_choice_for_det_product ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, chart_change_det q.2.2.1, chart_change_det r.2.2.1, place_subalgebra_1 q.2.2.1, (homogeneous_relations_change_basis C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem section_derivative_det_composition (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) : (exists_section_derivative_matrix (toP c (c z))).det * (F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det) =
    normalized_coordinate_ratio ψ F c c' (c z) * (exists_section_derivative_matrix (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z))).det := by
  have k : (exists_section_derivative_matrix (map_prod_det ψ z ∘L toP c (c z))).det = (exists_section_derivative_matrix (toP c' (c' (ψ z)) ∘L fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z))).det := by
    rw [addition_formula_derivatives C hψ h]
  rw [((C.period_function_space n).1 _ (admissible_map_prod_det C hψ z)).2.2.1, ((C.period_function_space n).1 _ (chart_operator_admissible C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [chart_change_det h.2.2.1]
  linear_combination F z * k

theorem top (C : DifferentialHypotheses) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) :
    analytic_at_point (local_section_value_1 (fun z => F z * (exists_section_derivative_matrix (map_prod_det ψ z)).det) c) (c z) := by
  refine analytic_at_of_eventually_differentiable_1 h.2.2.1 ((aeval_pi_1 hψ.1 h).mono fun x q => ?_)
  refine ((differentiable_at_normalization C hψ q).mul (cont_diff_at_transition C (integral_of_derivation_valuation_bounds C hψ q))).congr_of_eventuallyEq (eventually_eq_of_chart_comp q.2.2.1 ((aeval_pi_1 hψ.1 q).mono fun x' r => ?_))
  show (exists_section_derivative_matrix (toP c (c x'))).det * (F (c.symm (c x')) * (exists_section_derivative_matrix (map_prod_det ψ (c.symm (c x')))).det) =
    normalized_coordinate_ratio ψ F c c' (c x') * (exists_section_derivative_matrix (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact section_derivative_det_composition C hψ r

theorem section_derivative_matrix_id : exists_section_derivative_matrix (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [exists_section_derivative_matrix, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem cont_diff_at_complex_linear_apply {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem continuous_at_gram_of_coordinates (C : DifferentialHypotheses) (G : ExteriorOperatorData n V) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.number_field_extension_property n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (local_section_transform_3 X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : transform_compatible n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (local_section_transform_3 X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := local_section_transform_3 X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => normalized_coordinate_ratio ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := normalized_coordinate_ratio ψ F c c') (differentiable_at_normalization C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖normalized_coordinate_ratio ψ F c c' (c x)‖ ^ 2 / (local_section_transform_3 X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.period_function_space n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [aeval_pi_1 hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, height_succ_le_pow_two⟩ := (C.period_function_space n).1 _ (chart_operator_admissible C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [chart_change_det q.2.2.1, local_section_transform_3, c'.left_inv q.2.2.2, (height_succ_le_pow_two _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : DifferentialHypotheses) (G : ExteriorOperatorData n V) (hψ : DifferentialPointConfiguration ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (section_linearization c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, determinant_bounds_of_local_subgroups⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * (exists_section_derivative_matrix (section_linearization c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.period_function_space n).1 _ l.1).2.2.1, i, section_derivative_matrix_id, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (map_prod_det ψ z) = G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, addition_formula_derivatives C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (map_prod_det ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (section_linearization c' (c' (ψ z))) G.top)))
  have sc : (exists_section_derivative_matrix (toP c' (c' (ψ z)))).det * F z * (exists_section_derivative_matrix (section_linearization c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, ExteriorOperatorData.over, map_smul, k', (determinant_bounds_of_local_subgroups _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem smooth_exterior_expression (C : DifferentialHypotheses) (G : ExteriorOperatorData n V) (hc : differentiable_chart_transitions c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, continuous_linear_family_condition_1 ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.section_operator_1 (G.exterior_operator_local_estimate l) c') (c' x) ∧
      G.extend_finsupp_equiv (fun y => G.section_operator_1 (G.exterior_operator_local_estimate l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, matrix_submodule_bound_combined, -⟩ := C.number_field_extension_property n V G X
  have cont_diff_at_smul_fderiv_apply := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.section_operator_1 (G.exterior_operator_local_estimate []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' cont_diff_at_smul_fderiv_apply y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (coordinate_field.local_submodule_congr_eventually_eq G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [ExteriorOperatorData.extend_finsupp_equiv, exists_simple_lie_algebra_realization]
  | cons ν l ih =>
    intro x hx
    obtain ⟨ist_101, ite_101⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, eventually_zero_of_wronskian_eq_zero, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, ResidueBasisLifts ν c' W x := ⟨_, (C.ContinuousDifferential_1 n X c0 c' x h0.1 hc h0.2.1 hx).1 ν eventually_zero_of_wronskian_eq_zero h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.exterior_operator_local_estimate (ν :: l) = (fun x => G.translated_coordinate_estimate (ν x)) * G.exterior_operator_local_estimate l := funext fun x => by simp [ExteriorOperatorData.exterior_operator_local_estimate]
    have e : G.section_operator_1 (G.exterior_operator_local_estimate (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.translated_coordinate_estimate (fderiv ℝ W y) * G.section_operator_1 (G.exterior_operator_local_estimate l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' cont_diff_at_smul_fderiv_apply y hy).1 _).2.2, ((matrix_submodule_bound_combined c' hc y hy).2.2.2.2.2.2.1 ν).1, (coordinate_field.exists_translate_same_section_operator G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.translated_coordinate_estimate (fderiv ℝ W y)) (c' x) := (coordinate_field.cont_diff_translated_coordinate G).contDiffAt.comp _ (coordinate_field.fderiv_block_component w)
    refine ⟨(s1.mul ist_101).congr_of_eventuallyEq e,
      (coordinate_field.local_submodule_congr_eventually_eq G (f' := fun y => G.translated_coordinate_estimate (fderiv ℝ W y) (G.section_operator_1 (G.exterior_operator_local_estimate l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.decode_assignment n V G _ _ (cont_diff_at_complex_linear_apply G.top ist_101)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [ite_101, map_zero])

end nondegenerate_matrix_conditions

theorem continuous_list_of_differential_hypotheses : DifferentialHypotheses → continuous_measure_hypothesis_1 := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.integral_of_derivation_valuation_bounds z, mem_chart_source _ z, nondegenerate_matrix_conditions.top C hψ (nondegenerate_matrix_conditions.chart_at_center_eq_self ψ z)⟩, nondegenerate_matrix_conditions.admissible_map_prod_det C hψ,
    continuous_iff_continuousAt.2 fun z => nondegenerate_matrix_conditions.continuous_at_gram_of_coordinates C G hψ (nondegenerate_matrix_conditions.chart_at_center_eq_self ψ z), fun c c' z h => ⟨nondegenerate_matrix_conditions.integral_of_derivation_valuation_bounds C hψ h,
      nondegenerate_matrix_conditions.analytic_at_of_eventually_differentiable_1 h.2.2.1 ((nondegenerate_matrix_conditions.aeval_pi_1 hψ.1 h).mono fun x q => nondegenerate_matrix_conditions.differentiable_at_normalization C hψ q), nondegenerate_matrix_conditions.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨nondegenerate_matrix_conditions.cont_diff_at_complex_linear_apply G.top (nondegenerate_matrix_conditions.smooth_exterior_expression C G h.2.1 l hl x hx).1, (nondegenerate_matrix_conditions.smooth_exterior_expression C G h.2.1 l hl x hx).2⟩

end ProjectiveVarieties_1.centralizes_rational_vector

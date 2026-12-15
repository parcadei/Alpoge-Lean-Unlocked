import P.HomogeneousEliminationData_M21129
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.IntegralCoordinates_1
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : transform_compatible N} {y : E n}

theorem self_pairing_nonzero {x : E N} (h : x ≠ 0) : matrix_family_bilinear_form x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem sesquilinear_form_smul (a b : ℂ) (x z : E N) : matrix_family_bilinear_form (a • x) (b • z) = star a * b * matrix_family_bilinear_form x z := by
  rw [matrix_family_bilinear_form, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, matrix_family_bilinear_form]
theorem cont_diff_at_pairing (h : ContDiffAt ℝ ∞ p y) (h' : ContDiffAt ℝ ∞ p' y) : ContDiffAt ℝ ∞ (fun z => matrix_family_bilinear_form (p z) (p' z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (p z i) * p' z i) fun i _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 h i)).mul (contDiffAt_pi.1 h' i)
theorem pow_100 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
def transformed_chart_value (g : transform_compatible N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : ℂ := matrix_family_bilinear_form (g *ᵥ p₀ y) (p (φ y)) * (matrix_family_bilinear_form (p₀ y) (p₀ y))⁻¹
def W (g : transform_compatible N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : E n →L[ℝ] ℂ :=
  ∑ j, wedge_derivative_formula p (φ y) j • (derivation_eq_on_transcendence_basis j ∘L fderiv ℝ φ y) - ∑ j, wedge_derivative_formula p₀ y j • derivation_eq_on_transcendence_basis j + -((transformed_chart_value g p₀ p φ y)⁻¹ • fderiv ℝ (transformed_chart_value g p₀ p φ) y)
theorem eventually_map_ne_zero (h : parametrized_analytic_family_condition p y) : p y ≠ 0 := fun o => one_ne_zero (h.2 1 0 (by simp [o])).1
theorem smooth_at_transformed_chart (a₀ : parametrized_analytic_family_condition p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (transformed_chart_value g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (cont_diff_at_pairing (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((cont_diff_at_pairing c c).inv (self_pairing_nonzero (eventually_map_ne_zero a₀)))
theorem chart_linear_comp_eq_transition (a : AnalyticAt ℂ p y) (v : E n) : ∑ j, wedge_derivative_formula p y j * v j = matrix_family_bilinear_form (p y) (fderiv ℝ p y v) / matrix_family_bilinear_form (p y) (p y) := by
  have e : fderiv ℝ p y v = ∑ j, v j • exists_polynomial_eval_sum_det p y j := by
    rw [a.differentiableAt.fderiv_restrictScalars ℝ]
    refine (congrArg (fderiv ℂ p y) (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, exists_polynomial_eval_sum_det]
  rw [e, matrix_family_bilinear_form, dotProduct_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl
theorem wed_100 (a : parametrized_analytic_family_condition p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, wedge_derivative_formula p' (τ y) j * fderiv ℝ τ y v j = ∑ j, wedge_derivative_formula p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((pow_100 a').comp y (pow_100 t)).unique (((pow_100 u).smul (pow_100 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := self_pairing_nonzero (eventually_map_ne_zero a)
  have := star_ne_zero.2 s0
  rw [chart_linear_comp_eq_transition a', chart_linear_comp_eq_transition a.1, k, w, show ∀ x b c : E N, matrix_family_bilinear_form x (b + c) = matrix_family_bilinear_form x b + matrix_family_bilinear_form x c from fun _ _ _ => dotProduct_add _ _ _, sesquilinear_form_smul, sesquilinear_form_smul, sesquilinear_form_smul]
  field_simp
theorem analytic_chart_composition (a₀ : parametrized_analytic_family_condition p₀ y) (a : parametrized_analytic_family_condition p (φ y)) (h_loc_13222 : parametrized_analytic_family_condition p₀' (τ₀ y)) (a' : AnalyticAt ℂ p' (φ' (τ₀ y))) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ (φ y)) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s (φ y)) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' (τ₀ y))
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 (φ y), s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : transformed_chart_value g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' (τ₀ y) ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  have transfer_definable_iff_from_distinguished_model : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * transformed_chart_value g p₀' p' φ' (τ₀ z) = s (φ z) * transformed_chart_value g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [transformed_chart_value, transformed_chart_value, b, c.2, f.2, mulVec_smul, sesquilinear_form_smul, sesquilinear_form_smul, mul_inv]
    generalize (matrix_family_bilinear_form (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have shifted_commutator_sandwich_eq_zero : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((transfer_definable_iff_from_distinguished_model d').comp y (pow_100 t₀)).unique (((pow_100 t).comp y (transfer_definable_iff_from_distinguished_model d)).congr_of_eventuallyEq e)) v
  have mul_106 : s₀ y * fderiv ℝ (transformed_chart_value g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + transformed_chart_value g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (transformed_chart_value g p₀ p φ) y v + transformed_chart_value g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((pow_100 u₀).mul ((transfer_definable_iff_from_distinguished_model (smooth_at_transformed_chart h_loc_13222 a' d')).comp y (pow_100 t₀))).unique
      ((((pow_100 u).comp y (transfer_definable_iff_from_distinguished_model d)).mul (transfer_definable_iff_from_distinguished_model (smooth_at_transformed_chart a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := wed_100 a₀ h_loc_13222.1 t₀ u₀ e₀ v
  have scaled_product_le_scaled_sq := wed_100 a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have connected_invariant_open_comparison := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have card_orthogonal_set_le := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq mul_106))
  simp only [W, derivation_eq_on_transcendence_basis, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [shifted_commutator_sandwich_eq_zero, w, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, card_orthogonal_set_le, connected_invariant_open_comparison]
  field_simp
  ring

variable {J M : Type} [TopologicalSpace M] {G : J → GeneratedDegreeBound N} {ε : M → transform_compatible N} {c c' : AnalyticLocalSection n M} {x : M}
theorem aeval_pi_1 (h : HomogeneousEliminationData G ε c p x) : ∀ᶠ x' in 𝓝 x, HomogeneousEliminationData G ε c p x' :=
  (c.open_source.eventually_mem h.1).and ((c.continuousAt h.1).eventually h.2.eventually_nhds)
theorem differential_span_of_derivation_stability [ChartedSpace (E n) M] (h : differentiable_chart_transitions c) (h' : differentiable_chart_transitions c') (m : x ∈ c.source) (m' : x ∈ c'.source) :
    trdeg_of_independent_coordinate_polynomials (chartAt (E n) x) c' (chartAt (E n) x x) ∘L trdeg_of_independent_coordinate_polynomials c (chartAt (E n) x) (c x) = fderiv ℝ (c' ∘ c.symm) (c x) := by
  have o := mem_chart_source (E n) x
  have a := ((h' x x ⟨m', o⟩).2.restrictScalars ℝ).hasFDerivAt
  have e : chartAt (E n) x x = (chartAt (E n) x ∘ c.symm) (c x) := congrArg _ (c.left_inv m).symm
  refine (HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.comp (g := c' ∘ (chartAt (E n) x).symm) (c x) (by rw [← e]; exact a)
    ((h x x ⟨m, o⟩).1.restrictScalars ℝ).hasFDerivAt) ?_).fderiv.symm
  exact ((c.tendsto_symm m).eventually ((chartAt (E n) x).open_source.eventually_mem o)).mono fun z w =>
    congrArg c' ((chartAt (E n) x).left_inv w).symm
end ProjectiveVarieties_1.centralizes_rational_vector.IntegralCoordinates_1

open ProjectiveVarieties_1.centralizes_rational_vector.IntegralCoordinates_1 in
theorem ProjectiveVarieties_1.centralizes_rational_vector.analytic_differential_of_regularity : ProjectiveVarieties_1.centralizes_rational_vector.elimination_analytic_regularity → ProjectiveVarieties_1.centralizes_rational_vector.analytic_regularity_condition_7 → ProjectiveVarieties_1.centralizes_rational_vector.chart_compatibility_of_local_smoothness := by
  intro fl pt n N d J G₀ G Z₀ Z ε₀ ε Φ g i₀ i h
  choose c₀ c p₀ p h₀ h₁ q₀ q r cont_diff_at_smul_fderiv_apply using h
  have specialize_coefficients : ∀ {e : AnalyticLocalSection n Z₀.M} (e' : AnalyticLocalSection n Z.M) {x}, x ∈ e.source → (e' ∘ Φ ∘ e.symm) (e x) = e' (Φ x) := fun {e} e' _ m =>
    congrArg (fun z => e' (Φ z)) (e.left_inv m)
  refine ⟨fun x => W g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ∘L trdeg_of_independent_coordinate_polynomials (chartAt (E n) x) (c₀ x) (chartAt (E n) x x), fun x =>
    ⟨c₀ x, c x, wedge_derivative_formula (p₀ x), wedge_derivative_formula (p x), fun y => -Complex.log (transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y *
      (transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹), h₀ x, h₁ x, (q₀ x).1, (q x).1,
    (Eventually.and (fl n N _ (p₀ x) _ (q₀ x).2.self_of_nhds.1).2.2.1 (i₀.metric _ _ x (h₀ x) (q₀ x))).mono fun y o => by
      rw [o.2]
      exact o.1,
    (Eventually.and (fl n N _ (p x) _ (q x).2.self_of_nhds.1).2.2.1 (i.metric _ _ _ (h₁ x) (q x))).mono fun y o => by
      rw [o.2]
      exact o.1, ?_⟩⟩
  have t := (c₀ x).tendsto_symm (q₀ x).1
  have tendsto_inv_pow_at_top_zero : transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ≠ 0 := by
    rw [transformed_chart_value, specialize_coefficients _ (q₀ x).1]
    exact mul_ne_zero (r x) (inv_ne_zero (self_pairing_nonzero (eventually_map_ne_zero (q₀ x).2.self_of_nhds.1)))
  have cr := (smooth_at_transformed_chart (g := g) (p := p x) (q₀ x).2.self_of_nhds.1 (by rw [specialize_coefficients _ (q₀ x).1]; exact (q x).2.self_of_nhds.1.1)
    (cont_diff_at_smul_fderiv_apply x).self_of_nhds).continuousAt.mul (continuousAt_const (y := (transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹))
  have m0 : transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) * (transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈
      Complex.slitPlane := by
    rw [mul_inv_cancel₀ tendsto_inv_pow_at_top_zero]
    exact Complex.one_mem_slitPlane
  filter_upwards [(c₀ x).eventually_right_inverse' (q₀ x).1, t.eventually (aeval_pi_1 (q₀ x)),
    t.eventually (Φ.continuous.continuousAt.eventually (aeval_pi_1 (q x))), cont_diff_at_smul_fderiv_apply x,
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with y e a b s m
  replace m : transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y * (transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have a1 : parametrized_analytic_family_condition (p₀ x) y := (congrArg (parametrized_analytic_family_condition (p₀ x)) e).mp a.2.self_of_nhds.1
  have exists_residue_unit_generator := smooth_at_transformed_chart (g := g) (p := p x) a1 b.2.self_of_nhds.1.1 s
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp y (exists_residue_unit_generator.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun z => transformed_chart_value g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) z * _) y
    ((exists_residue_unit_generator.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero tendsto_inv_pow_at_top_zero)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  obtain ⟨-, t₀, s₀, u₀, e₀⟩ := (pt n N d J _ G₀ ε₀ (c₀ x) (c₀ _) (p₀ x) (p₀ _) _).2 ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 a).1
    ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 (q₀ _)).1
  obtain ⟨-, t₁, s₁, u₁, e₁⟩ := (pt n N d J _ G ε (c x) (c _) (p x) (p _) _).2 ((pt n N d J _ G ε _ (c x) _ (p x) _).1 b).1
    ((pt n N d J _ G ε _ (c x) _ (p x) _).1 (q _)).1
  have k := differential_span_of_derivation_stability (h₀ x) (h₀ _) a.1 (q₀ _).1
  have t' := (c₀ x).tendsto_symm a.1
  rw [e] at t₀ u₀ e₀ k t'
  refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg _ k)).trans (analytic_chart_composition (τ₀ := c₀ ((c₀ x).symm y) ∘ (c₀ x).symm)
    (φ := c x ∘ Φ ∘ (c₀ x).symm) a1 b.2.self_of_nhds.1 (q₀ _).2.self_of_nhds.1 ?_ t₀ t₁ u₀ u₁ s (cont_diff_at_smul_fderiv_apply _).self_of_nhds ?_ e₀ e₁ r1)
  · exact (congrArg (AnalyticAt ℂ _) (specialize_coefficients _ (q₀ _).1)).mpr (q _).2.self_of_nhds.1.1
  · filter_upwards [t'.eventually (aeval_pi_1 (q₀ _)), t'.eventually (Φ.continuous.continuousAt.eventually (aeval_pi_1 b))] with z v w
    exact (specialize_coefficients _ v.1).trans (congrArg (c ((c₀ x).symm y)) ((c x).left_inv w.1).symm)

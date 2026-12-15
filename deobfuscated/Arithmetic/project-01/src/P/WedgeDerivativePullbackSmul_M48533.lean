import P.ExistsIntermediateFieldWithIndepGenera_M97115
import P.WedgeDerivativePullbackSmul_M99393
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties_1.centralizes_rational_vector.AnalyticParametrization_1
open IntegralCoordinates_1 (self_pairing_nonzero sesquilinear_form_smul cont_diff_at_pairing pow_100 transformed_chart_value W chart_linear_comp_eq_transition)
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : transform_compatible N} {y : E n}

def analytic_on_complex_ball (p : E n → E N) (y : E n) : Prop := AnalyticAt ℂ p y ∧ p y ≠ 0
theorem smooth_at_transformed_chart (a₀ : analytic_on_complex_ball p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (transformed_chart_value g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (cont_diff_at_pairing (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((cont_diff_at_pairing c c).inv (self_pairing_nonzero a₀.2))
theorem wed_100 (a : analytic_on_complex_ball p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, wedge_derivative_formula p' (τ y) j * fderiv ℝ τ y v j = ∑ j, wedge_derivative_formula p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((pow_100 a').comp y (pow_100 t)).unique (((pow_100 u).smul (pow_100 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := self_pairing_nonzero a.2
  have := star_ne_zero.2 s0
  rw [chart_linear_comp_eq_transition a', chart_linear_comp_eq_transition a.1, k, w, show ∀ x b c : E N, matrix_family_bilinear_form x (b + c) = matrix_family_bilinear_form x b + matrix_family_bilinear_form x c from fun _ _ _ => dotProduct_add _ _ _, sesquilinear_form_smul, sesquilinear_form_smul, sesquilinear_form_smul]
  field_simp
theorem analytic_chart_composition {y₁ y₂ y₃ : E n} (b₁ : τ₀ y = y₁) (b₂ : φ y = y₂) (b₃ : φ' y₁ = y₃) (a₀ : analytic_on_complex_ball p₀ y) (a : analytic_on_complex_ball p y₂) (h_loc_13222 : analytic_on_complex_ball p₀' y₁)
    (a' : AnalyticAt ℂ p' y₃) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ y₂) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s y₂) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' y₁)
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 y₂, s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : transformed_chart_value g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' y₁ ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  subst b₁ b₂ b₃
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

variable {Z₀ Z : CompactChartedSpace n} {e₀ : Z₀.M → transform_compatible N} {e : Z.M → transform_compatible N} {Φ : Z₀.M ≃ₜ Z.M} {c₀ d₀ : AnalyticLocalSection n Z₀.M} {c d : AnalyticLocalSection n Z.M} {x : Z₀.M}
theorem specialize_coefficients (m : x ∈ c₀.source) : (c ∘ Φ ∘ c₀.symm) (c₀ x) = c (Φ x) := congrArg (fun z => c (Φ z)) (c₀.left_inv m)
variable (o : AnalyticLatticeHypotheses) (cl : analytic_section_differentiability_condition) (transfer_definable_iff_from_distinguished_model : chart_homeomorphism_compatible Φ) (q₀ : local_section_compatibility e₀ c₀ p₀ x) (q : local_section_compatibility e c p (Φ x))
include o transfer_definable_iff_from_distinguished_model q₀ q
theorem cont_diff_at_smul_fderiv_apply : ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) (c₀ x) :=
  ((o.D1 n Z₀).2.2.2.1 c₀ (adjoin_generator_comparison Φ c) ((o.D1 n Z₀).1 c₀ q₀.1).1 (((o.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 transfer_definable_iff_from_distinguished_model).2 c ((o.D1 n Z).1 c q.1).1) x
    ⟨q₀.2.1, trivial, q.2.1⟩).1
theorem exists_nonzero_twisted_power_sum : ContDiffAt ℝ ∞ (transformed_chart_value g p₀ p (c ∘ Φ ∘ c₀.symm)) (c₀ x) :=
  smooth_at_transformed_chart (AnalyticMatrices.val q₀).1 (by rw [specialize_coefficients q₀.2.1]; exact (AnalyticMatrices.val q).1.1) (cont_diff_at_smul_fderiv_apply o transfer_definable_iff_from_distinguished_model q₀ q)
include cl
theorem homogeneous_relations_change_basis (r : transformed_chart_value g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0) (l₀ : local_section_compatibility e₀ d₀ p₀' x) (l : local_section_compatibility e d p' (Φ x)) :
    W g p₀' p' (d ∘ Φ ∘ d₀.symm) (d₀ x) ∘L trdeg_of_independent_coordinate_polynomials c₀ d₀ (c₀ x) = W g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) := by
  obtain ⟨s₀, u₀, f₀⟩ := AnalyticMatrices.exists_rescaled_parameter_bounds o cl q₀ l₀
  obtain ⟨s, u, f⟩ := AnalyticMatrices.exists_rescaled_parameter_bounds o cl q l
  refine analytic_chart_composition (τ₀ := d₀ ∘ c₀.symm) (congrArg d₀ (c₀.left_inv q₀.2.1)) (specialize_coefficients q₀.2.1) (specialize_coefficients l₀.2.1) (AnalyticMatrices.val q₀).1 (AnalyticMatrices.val q).1 (AnalyticMatrices.val l₀).1
    (AnalyticMatrices.val l).1.1 (AnalyticMatrices.ana_103 o q₀.1 l₀.1 q₀.2.1 l₀.2.1) (AnalyticMatrices.ana_103 o q.1 l.1 q.2.1 l.2.1) u₀ u (cont_diff_at_smul_fderiv_apply o transfer_definable_iff_from_distinguished_model q₀ q) (cont_diff_at_smul_fderiv_apply o transfer_definable_iff_from_distinguished_model l₀ l) ?_ f₀ f r
  have t := c₀.tendsto_symm q₀.2.1
  filter_upwards [t.eventually (AnalyticMatrices.ev l₀), t.eventually (Φ.continuous.continuousAt.eventually (AnalyticMatrices.ev q))] with z v w
  exact (specialize_coefficients v.2.1).trans (congrArg d (c.left_inv w.2.1).symm)
end ProjectiveVarieties_1.centralizes_rational_vector.AnalyticParametrization_1

namespace ProjectiveVarieties_1.centralizes_rational_vector
open AnalyticParametrization_1 in
open IntegralCoordinates_1 (self_pairing_nonzero transformed_chart_value W) in
theorem analytic_lattice_regular_estimate : AnalyticLatticeHypotheses → analytic_section_differentiability_condition → compatible_chart_transform_of_trace_ne_zero := by
  intro o cl n N Z₀ Z e₀ e γ₀ γ Φ i₀ i transfer_definable_iff_from_distinguished_model h
  choose P₀ Q₀ using fun x => (i₀.1 x).2 _ (Z₀.integral_of_derivation_valuation_bounds x) (mem_chart_source _ x)
  choose P Q using fun x => (i.1 (Φ x)).2 _ (Z.integral_of_derivation_valuation_bounds (Φ x)) (mem_chart_source _ _)
  refine ⟨fun x => W 1 (P₀ x) (P x) (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x), fun x c₀ c h₀ h₁ m₀ m₁ => ?_⟩
  obtain ⟨p₀, q₀⟩ := (i₀.1 x).2 c₀ h₀ m₀
  obtain ⟨p, q⟩ := (i.1 _).2 c h₁ m₁
  have tendsto_inv_pow_at_top_zero : transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0 := by
    rw [transformed_chart_value, specialize_coefficients m₀, one_mulVec]
    refine mul_ne_zero ((((cl N Empty Empty.elim _).2.2.2.1 (AnalyticMatrices.val q₀).1.2).2.2 _ (AnalyticMatrices.val q).1.2).2.1 ?_) (inv_ne_zero (self_pairing_nonzero (AnalyticMatrices.val q₀).1.2))
    rw [(AnalyticMatrices.val q₀).2, (AnalyticMatrices.val q).2]
    exact h x
  generalize hr : transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) = ρ at tendsto_inv_pow_at_top_zero
  refine ⟨wedge_derivative_formula p₀, wedge_derivative_formula p, fun y => -Complex.log (transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹), (i₀.2 _ _ _ q₀).2, (i.2 _ _ _ q).2,
    (c₀.eventually_nhds _ m₀).2 ?_⟩
  have cr : ContinuousAt (fun z => transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹) x :=
    ((exists_nonzero_twisted_power_sum (g := 1) o transfer_definable_iff_from_distinguished_model q₀ q).continuousAt.comp (c₀.continuousAt m₀)).mul continuousAt_const
  have m0 : transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) * ρ⁻¹ ∈ Complex.slitPlane := by
    rw [hr, mul_inv_cancel₀ tendsto_inv_pow_at_top_zero]
    exact Complex.one_mem_slitPlane
  filter_upwards [AnalyticMatrices.ev q₀, Φ.continuous.continuousAt.eventually (AnalyticMatrices.ev q),
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with z a b m
  replace m : transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have exists_residue_unit_generator := exists_nonzero_twisted_power_sum (g := 1) o transfer_definable_iff_from_distinguished_model a b
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp (c₀ z) (exists_residue_unit_generator.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun y => transformed_chart_value 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹) (c₀ z)
    ((exists_residue_unit_generator.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero tendsto_inv_pow_at_top_zero)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  refine Eq.trans ?_ (homogeneous_relations_change_basis o cl transfer_definable_iff_from_distinguished_model a b r1 (Q₀ z) (Q z))
  unfold local_section_differential_1
  rw [nondegenerate_matrix_conditions.to_point_chart_eq a.2.1, c₀.left_inv a.2.1]
end ProjectiveVarieties_1.centralizes_rational_vector

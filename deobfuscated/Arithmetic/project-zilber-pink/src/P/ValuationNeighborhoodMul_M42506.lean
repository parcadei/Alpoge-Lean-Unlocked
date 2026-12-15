import Mathlib
import P.ExistsIntegralCommutatorExpansion_M20025
import P.DirectionalDerivativeEqChartFderiv_M70275
import P.HolomorphicBoundOfPolynomialMul_M12299
import P.BoundedProductMem_M76668
import P.PairingRadicalEqZero_M95035
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open Matrix MvPolynomial Filter Topology Asymptotics

section h_arg_10978
variable {D : IsHypersurfacePresentation}

theorem continuous_within_at_of_germ (ch : holds_after_finite_extension.HomogeneousConePresentation D) (cont_diff_at_transition : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion) {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    ContinuousWithinAt f D.X y := by
  have prepend_two_weights := (holds_after_finite_extension.AnalyticMap_3.integral_of_derivation_valuation_bounds ch cont_diff_at_transition f).1 hf
  refine ((prepend_two_weights _ (ch.bij.2 y hy).1).continuousAt.comp_continuousWithinAt (ch.ana_103.2 y hy)).congr (fun z hz => ?_) ?_
  · simp [Function.comp, (ch.bij.2 z hz).2.1]
  · simp [Function.comp, (ch.bij.2 y hy).2.1]

theorem differentiable_point_germ_congr_1 {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f) (e : ∀ y ∈ D.X, g y = f y) : D.DifferentiablePointGerm g := by
  obtain ⟨φ, a, b⟩ := hf
  exact ⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩

theorem valuation_neighborhood_mul_1 {f c : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (h : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y j) (hc : ContinuousWithinAt c D.X y) :
    multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fun z => c z * f z) y j := by
  unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition at *
  exact ((hc.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _

theorem valuation_neighborhood_sum {ι : Type} [Fintype ι] {f : ι → complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (h : ∀ i, multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (f i) y j) :
    multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fun z => ∑ i, f i z) y j := by
  unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition at *
  exact (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _

theorem valuation_neighborhood_congr {f f' : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (e : f =ᶠ[𝓝[D.X] y] f') :
    multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y j ↔ multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f' y j := by
  unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition; exact isBigO_congr e EventuallyEq.rfl

theorem valuation_neighborhood_iff_of_eq {f f' : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (e : ∀ z ∈ D.X, f z = f' z) :
    multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y j ↔ multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f' y j :=
  valuation_neighborhood_congr (eventually_mem_nhdsWithin.mono fun z hz => e z hz)

theorem valuation_neighborhood_of_local_bound {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (h : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y (j + 1)) : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y j := by
  unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition at *
  exact h.trans (((isBigO_refl (fun z => ‖z - y‖ ^ j) _).mul
    (((by fun_prop : Continuous fun z : complex_coordinate_condition D.n ℝ => ‖z - y‖).continuousAt.tendsto.isBigO_one ℝ).mono
      nhdsWithin_le_nhds)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)

theorem eq_zero_of_succ_neighborhood {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (h : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y (j + 1)) (hy : y ∈ D.X) : f y = 0 := by
  unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition at h
  exact h.eq_zero_imp.self_of_nhdsWithin hy (by simp)

theorem valuation_neighborhood_pred {f c : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} {j : ℕ} (h : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fun z => c z * f z) y j)
    (hc : ContinuousWithinAt c D.X y) (h0 : c y ≠ 0) : multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D f y j := by
  have := valuation_neighborhood_mul_1 h (hc.inv₀ h0)
  refine (valuation_neighborhood_congr ?_).1 this
  exact (hc.eventually_ne h0).mono fun z hz => inv_mul_cancel_left₀ hz _

theorem det_update_row_eq_adjugate_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (A.updateRow i v).det = ∑ l, (adjugate Aᵀ) i l * v l := by
  have : A.updateRow i v = ((Aᵀ).updateCol i v)ᵀ := by rw [← updateRow_transpose, transpose_transpose]
  rw [this, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem coordinate_eq_sum_row_replacement {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hA : A.det ≠ 0) (l : Fin n) :
    v l = (A.det)⁻¹ * ∑ i, A i l * (A.updateRow i v).det := by
  have e : Aᵀ *ᵥ (fun i => (A.updateRow i v).det) = A.det • v := by
    have : (fun i => (A.updateRow i v).det) = adjugate Aᵀ *ᵥ v := funext fun i => by rw [det_update_row_eq_adjugate_sum]; rfl
    rw [this, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec, one_mulVec]
  have := congrFun e l
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hA]

theorem product_ring_eval_at_one {M w : ℕ} (r : BoundedProductRing D M w) (y : D.X) : fif_100 r y = r.1 (y, 1) := by
  simp [fif_100, y.2]

end h_arg_10978

theorem polynomial_condition_of_theta_relations (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cont_diff_at_transition : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion) (h_arg_3898 : multivariate_polynomial_degree_condition_1) (field_bound_of_polynomial_condition : valuation_extension_neighborhood_principle) (h_arg_13458 : valuation_neighborhood_iff_arithmetic_action) (S : DerivationEmbeddingInvariance) : polynomial_coordinate_descent S := by
  intro n
  refine ⟨0, fun D Γ M w Ξ Y s 𝔇 β hh x δ _ h_le_3895 h_loc_19869 _ => ?_⟩
  obtain ⟨ch⟩ := holds_after_finite_extension.AnalyticDifferentiation_5.ex hc ce cont_diff_at_transition D
  obtain ⟨_, _, h_arg_4942, h_le_6858⟩ := h_le_3895.norm_kronecker_eq_mul.1
  have R := h_arg_3898 D M w
  have affine_pullback_mem : ∀ r : BoundedProductRing D M w, fif_100 r ∈ D.affine_pullback_mem := R.2.1
  have eq_of_power_products_eq : ∀ k r, r ∈ invariant_forms_submodule M w Γ k ↔ indexed_polynomial_row.is_weight_form D Γ (w * k) (fif_100 r) ∧ r.1 = hat D k (fif_100 r) := R.2.2.2.2 Γ h_le_6858
  have h_iff_36 : ∀ k r, r ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k ↔ indexed_polynomial_row.is_weight_form D (D.norm_kronecker_eq_mul M) (w * k) (fif_100 r) ∧ r.1 = hat D k (fif_100 r) :=
    R.2.2.2.2 (D.norm_kronecker_eq_mul M) (h_arg_4942.trans h_le_6858)
  have h_loc_15646 : ∀ r : BoundedProductRing D M w, ∀ y ∈ D.X, ContinuousWithinAt (fif_100 r) D.X y := fun r y hy => continuous_within_at_of_germ ch cont_diff_at_transition (affine_pullback_mem r).1 hy
  have family_bound_add_2 : ∀ a b : BoundedProductRing D M w, fif_100 (a + b) = fun z => fif_100 a z + fif_100 b z := fun a b => funext fun z => by
    unfold fif_100; split_ifs <;> simp
  have map_pointwise_mul : ∀ a b : BoundedProductRing D M w, fif_100 (a * b) = fun z => fif_100 a z * fif_100 b z := fun a b => funext fun z => by
    unfold fif_100; split_ifs <;> simp
  have finite_family_zero : fif_100 (0 : BoundedProductRing D M w) = fun _ => 0 := funext fun z => by unfold fif_100; split_ifs <;> simp
  have key : ∀ (y : D.X) j (r : BoundedProductRing D M w), r ∈ compatible_derivation y j ↔ multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 r) y j := by
    intro y j
    let I : Ideal (BoundedProductRing D M w) :=
      { carrier := {r | multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 r) y j}
        zero_mem' := by
          show multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 (0 : BoundedProductRing D M w)) y j
          rw [finite_family_zero]; unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition; exact isBigO_zero _ _
        add_mem' := fun {a b} ha hb => by
          show multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 (a + b)) y j
          rw [family_bound_add_2]; unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition at *; exact ha.add hb
        smul_mem' := fun c r hr => by
          show multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fif_100 (c * r)) y j
          rw [map_pointwise_mul]; exact valuation_neighborhood_mul_1 hr (h_loc_15646 c y y.2) }
    have : (compatible_derivation y j : Ideal (BoundedProductRing D M w)) = I := Ideal.span_eq I
    intro r; rw [this]; rfl
  obtain ⟨hβ, ⟨m, h_monic_9, -⟩, hwr⟩ := h_le_3895.matrix_condition_of_graded_generators
  have h_loc_23680 : D.DifferentiablePointGerm hh := h_monic_9.1.1
  have hs : ∀ i, D.DifferentiablePointGerm (s · i) := fun i => differentiable_point_germ_congr_1 (affine_pullback_mem (x i)).1 fun z hz => by
    rw [product_ring_eval_at_one (x i) ⟨z, hz⟩, (h_loc_19869 i).1]; simp [hat]
  let AffineLieDomainMap : complex_coordinate_condition D.n ℝ → Matrix (Fin (W.differential_anticommutes_with_action D + 1)) (Fin (W.differential_anticommutes_with_action D + 1)) ℂ := fun z =>
    of fun j => Fin.cons (s z j) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) z
  have hW : ∀ y ∈ D.X, ContinuousWithinAt AffineLieDomainMap D.X y := fun y hy => by
    refine continuousWithinAt_pi.2 fun j => continuousWithinAt_pi.2 fun l => ?_
    refine Fin.cases ?_ (fun a => ?_) l
    · simp only [AffineLieDomainMap, of_apply, Fin.cons_zero]; exact continuous_within_at_of_germ ch cont_diff_at_transition (hs j) hy
    · simp only [AffineLieDomainMap, of_apply, Fin.cons_succ]; exact continuous_within_at_of_germ ch cont_diff_at_transition ((field_bound_of_polynomial_condition D β hβ).1 a _ _ 0 (hs j) (hs j)).1 hy
  refine ⟨⟨fun y t k r hr => ?_, fun y => ?_, fun y j k r hr => ?_⟩, fun r y j => key y j r⟩
  · have e := ((eq_of_power_products_eq k r).1 hr).2
    show r.1 (y, t) = t ^ k * r.1 (y, 1)
    rw [e]; simp [hat]
  · refine ⟨eq_top_iff.2 fun r _ => (key y 0 r).2 ?_, fun j r hr => ⟨(key y j r).2 (valuation_neighborhood_of_local_bound ((key y (j + 1) r).1 hr)), ?_⟩⟩
    · unfold multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition; exact ((h_loc_15646 r y y.2).tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
    · have := eq_zero_of_succ_neighborhood ((key y (j + 1) r).1 hr) y.2
      rw [product_ring_eval_at_one] at this
      exact this
  · have hrM : r ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k := (h_iff_36 k r).2
      ⟨⟨((eq_of_power_products_eq k r).1 hr).1.1, fun γ hγ => ((eq_of_power_products_eq k r).1 hr).1.2 γ (h_arg_4942 hγ)⟩, ((eq_of_power_products_eq k r).1 hr).2⟩
    have hD : ∀ i, ∀ z ∈ D.X, fif_100 (δ i r) z = hh z * ((AffineLieDomainMap z).updateRow i
        (Fin.cons (k * fif_100 r z) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (fif_100 r) z)).det := fun i z hz => (h_loc_19869 i).2 k r hrM z hz
    have hg := (affine_pullback_mem r).1
    have def_101 := ((h_arg_13458 D).1 β (fif_100 r) hβ hg y y.2).2 j
    have hadj : ContinuousWithinAt (fun z => adjugate (AffineLieDomainMap z)ᵀ) D.X y :=
      (continuous_id.matrix_transpose.matrix_adjugate).continuousAt.comp_continuousWithinAt (hW y y.2)
    refine ⟨fun hr1 i => ?_, fun hD0 hr0 hδ => ?_⟩
    · rw [key]
      obtain ⟨-, ga⟩ := def_101.1 ((key y (j + 1) r).1 hr1)
      rw [valuation_neighborhood_iff_of_eq (hD i)]
      refine valuation_neighborhood_mul_1 ?_ (continuous_within_at_of_germ ch cont_diff_at_transition h_loc_23680 y.2)
      rw [valuation_neighborhood_iff_of_eq (fun z _ => det_update_row_eq_adjugate_sum (AffineLieDomainMap z) _ i)]
      refine valuation_neighborhood_sum fun l => valuation_neighborhood_mul_1 ?_
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun A : Matrix (Fin (W.differential_anticommutes_with_action D + 1)) (Fin (W.differential_anticommutes_with_action D + 1)) ℂ => A i l).continuousAt.comp_continuousWithinAt hadj)
      refine Fin.cases ?_ (fun a => ?_) l
      · simp only [Fin.cons_zero]
        exact valuation_neighborhood_mul_1 (valuation_neighborhood_of_local_bound ((key y (j + 1) r).1 hr1)) continuousWithinAt_const
      · simp only [Fin.cons_succ]; exact ga a
    · have e1 : eval_inv_action y 1 (aeval x 𝔇) = eval (s y) 𝔇 := by
        rw [show eval_inv_action y 1 (aeval x 𝔇) = ((eval_inv_action y 1).comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
        have hx : (fun i => eval_inv_action y 1 (x i)) = s y := funext fun i => by
          show (x i).1 (y, 1) = s y i
          rw [(h_loc_19869 i).1]; simp [hat]
        rw [hx, MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
      rw [e1, hwr y y.2] at hD0
      obtain ⟨log_height_linear_family, hw0⟩ := mul_ne_zero_iff.1 hD0
      have symmetric_shear_conjugation : fif_100 r y = 0 := by rw [product_ring_eval_at_one]; exact hr0
      have h_loc_19016 : ∀ i, multivariate_polynomial_analytic_hypothesis.valuation_neighborhood_condition D (fun z => ((AffineLieDomainMap z).updateRow i
          (Fin.cons (k * fif_100 r z) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (fif_100 r) z)).det) y j := fun i => by
        have := (key y j _).1 (hδ i)
        rw [valuation_neighborhood_iff_of_eq (hD i)] at this
        exact valuation_neighborhood_pred this (continuous_within_at_of_germ ch cont_diff_at_transition h_loc_23680 y.2) log_height_linear_family
      have dif_105 : ContinuousWithinAt (fun z => (AffineLieDomainMap z).det) D.X y :=
        (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hW y y.2)
      have h_loc_12455 : (AffineLieDomainMap y).det ≠ 0 := hw0
      rw [key]
      refine def_101.2 ⟨symmetric_shear_conjugation, fun a => ?_⟩
      have ev : (fun z => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (fif_100 r) z) =ᶠ[𝓝[D.X] (y : complex_coordinate_condition D.n ℝ)] fun z => ((AffineLieDomainMap z).det)⁻¹ *
          ∑ i, AffineLieDomainMap z i a.succ * ((AffineLieDomainMap z).updateRow i (Fin.cons (k * fif_100 r z) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (fif_100 r) z)).det :=
        (dif_105.eventually_ne h_loc_12455).mono fun z hz => by
          have := coordinate_eq_sum_row_replacement (AffineLieDomainMap z) (Fin.cons (k * fif_100 r z) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (fif_100 r) z) hz a.succ
          simpa using this
      rw [valuation_neighborhood_congr ev]
      refine valuation_neighborhood_mul_1 (valuation_neighborhood_sum fun i => valuation_neighborhood_mul_1 (h_loc_19016 i) ?_) (dif_105.inv₀ h_loc_12455)
      exact ((continuous_apply a.succ).comp (continuous_apply i) :
        Continuous fun A : Matrix (Fin (W.differential_anticommutes_with_action D + 1)) (Fin (W.differential_anticommutes_with_action D + 1)) ℂ => A i a.succ).continuousAt.comp_continuousWithinAt (hW y y.2)

theorem polynomial_relations_of_even_theta (S : DerivationEmbeddingInvariance) : polynomial_coordinate_descent S :=
  polynomial_condition_of_theta_relations finite_scale_index.L.lie_norm_bound finite_scale_index.L.lie_matrix_norm_bound is_admissible_matrix.holds_for_admissible_forms.Q.cont_diff_at_transition
    (finite_set_of_trace_nondegeneracy (finite_scale_index.L.lie_trace_nondegeneracy_of_extension finite_scale_index.L.lie_norm_bound finite_scale_index.L.lie_matrix_norm_bound finite_scale_index.L.hypersurface_analytic_matrix_condition finite_scale_index.L.zilber_pink_height_bound_holds_2)) valuation_extension_principle_holds_2 polynomial_substitution_condition_holds_2 S

end finite_scale_index.IntegralFieldExtensions_4

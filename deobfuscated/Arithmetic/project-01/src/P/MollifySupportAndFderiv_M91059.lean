import P.IsIntegralOfPrimeLocalTests_M62199

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector.weighted_index_family
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : AnalyticLocalSection n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev supported_monomial_degree_bound (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def mollify_support_and_fderiv (G : ExteriorOperatorData n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def ParameterIdentities (F : (E n → V) → E n → V) : Prop := ∀ A f, supported_on A f → (∃ A', supported_on A' (F f)) ∧
  ∀ A' f' (a : ℂ), supported_on A' f' → F (a • f + f') = a • F f + F f'

theorem exists_linear_map_of_smul_add {M : ℝ} (h : operator_bound F M) : ParameterIdentities F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem supported_on_monomial (h : supported_on A χ) : supported_on A (supported_monomial_degree_bound V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [supported_monomial_degree_bound, h.2.2 y hy, zero_smul]⟩
theorem complex_of_rooted_direction_system (h : supported_on A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem supported_on_mollify (h : supported_on A χ) : supported_on A (mollify_support_and_fderiv G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (complex_of_rooted_direction_system h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [mollify_support_and_fderiv, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem cont_diff_linear_apply (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem supported_on_apply (h : supported_on A α) (hf : ContDiff ℝ ∞ f) : supported_on A fun y => α y (f y) :=
  ⟨h.1, cont_diff_linear_apply h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem smooth_pointwise_mul (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem supported_on_mul (h : supported_on A α) (h' : ContDiff ℝ ∞ β) : (supported_on A fun y => α y * β y) ∧ supported_on A fun y => β y * α y :=
  ⟨⟨h.1, smooth_pointwise_mul h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, smooth_pointwise_mul h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem supported_on_sub_union (h : supported_on A f) (h' : supported_on A' f') : supported_on (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem deriv_adjoint_exponential_sub_add (h : supported_on A f) (h' : supported_on A' f') (a : ℂ) : G.deriv_adjoint_exponential (a • f + f') = a • G.deriv_adjoint_exponential f + G.deriv_adjoint_exponential f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, dependent_pair_germ_bound j (a • f + f') y = a • dependent_pair_germ_bound j f y + dependent_pair_germ_bound j f' y := fun j => by
    simp only [dependent_pair_germ_bound, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, exists_simple_lie_algebra_realization j (a • f + f') y = a • exists_simple_lie_algebra_realization j f y + exists_simple_lie_algebra_realization j f' y := fun j => by
    simp only [exists_simple_lie_algebra_realization, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem ext_add (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [ExteriorOperatorData.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [ExteriorOperatorData.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem paired_representation_add {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    paired_representation_product_bound G c α F β u = paired_representation_product_bound G c α F₁ β u + paired_representation_product_bound G c α F₂ β u := by
  unfold paired_representation_product_bound
  rw [h, ← ext_add]
  simp only [Pi.add_apply, map_add]
theorem paired_representation_product_bound_congr {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    paired_representation_product_bound G c α F β u = paired_representation_product_bound G c α F₁ β u := by
  unfold paired_representation_product_bound
  rw [h]
theorem exi_112 (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem le_abs_mul_of_le_mul {a C : ℝ} (h : a ≤ C * exists_square_decomposition_of_quartic f) : a ≤ |C| * exists_square_decomposition_of_quartic f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : DifferentialHypotheses) (K : ProjectiveImageCriterion G Z)
include H

theorem supported_on_adjoint_derivative (h : supported_on A f) : supported_on A (G.deriv_adjoint_exponential f) := by
  obtain ⟨κ, hκ⟩ := H.integral_polynomial_hypothesis.1 n
  obtain ⟨C, h5⟩ := H.integral_polynomial_hypothesis.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem adjoint_composition_bound {C : ℝ} (hF : ParameterIdentities F) (h : ∀ A f, supported_on A f → exists_square_decomposition_of_quartic (G.deriv_adjoint_exponential (F f)) ≤ C * exists_square_decomposition_of_quartic f) : operator_bound (fun f => G.deriv_adjoint_exponential (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, supported_on_adjoint_derivative H hB⟩, le_abs_mul_of_le_mul (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.deriv_adjoint_exponential (F (a • f + f')) = a • G.deriv_adjoint_exponential (F f) + G.deriv_adjoint_exponential (F f')
  rw [e A' f' a hf', deriv_adjoint_exponential_sub_add hB hB']
theorem mollify_lipschitz_bound (G : ExteriorOperatorData n V) {κ : E n → ℝ} (hκ : LipschitzCutoff κ) {ε : ℝ} (hε : ε > 0) : operator_bound (mollify_at κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.integral_polynomial_hypothesis.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem mollify_derivative_formula (h : supported_on A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.deriv_adjoint_exponential (fun z => supported_monomial_degree_bound V χ z (f z)) y = supported_monomial_degree_bound V χ y (G.deriv_adjoint_exponential f y) + mollify_support_and_fderiv G χ y (f y) :=
  ((H.decode_assignment n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (complex_of_rooted_direction_system h).contDiffAt).1
theorem representation_derivative_compatibility (cont_diff_at_smul_fderiv_apply : is_regular_section c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.deriv_adjoint_exponential (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c cont_diff_at_smul_fderiv_apply y hy
theorem supported_on_representation (cont_diff_at_smul_fderiv_apply : is_regular_section c) (sub : A ⊆ c.target) (h : supported_on A β) (s : K.S) : supported_on A fun z => β z (G.rep (K.ι s) c z) :=
  (H.intermediate_field_property_2.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (representation_derivative_compatibility H K cont_diff_at_smul_fderiv_apply s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem paired_representation_monomial (cont_diff_at_smul_fderiv_apply : is_regular_section c) (sub : A ⊆ c.target) (h : supported_on A χ) (hβ : supported_on A β) (hF : ParameterIdentities F) {s w : K.S}
    (e : K.ι w = paired_representation_product_bound G c (supported_monomial_degree_bound V χ) F β (K.ι s)) :
    K.ι (K.d w) = paired_representation_product_bound G c (supported_monomial_degree_bound V χ) (fun f => G.deriv_adjoint_exponential (F f)) β (K.ι s) + paired_representation_product_bound G c (mollify_support_and_fderiv G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (supported_on_representation H K cont_diff_at_smul_fderiv_apply sub hβ s)
  rw [K.d_eq, e]
  unfold paired_representation_product_bound
  rw [((H.D2 n V G Z).2.2.2 c A _ cont_diff_at_smul_fderiv_apply sub (supported_on_apply (supported_on_monomial h) hB.2.1)).2.2, ← ext_add]
  exact congrArg _ (funext fun y => mollify_derivative_formula H h hB.2.1.contDiffAt)
theorem paired_representation_bound_2 (cont_diff_at_smul_fderiv_apply : is_regular_section c) (sub : A ⊆ c.target) (h : supported_on A χ) (hF : ParameterIdentities F) (s : K.S) :
    paired_representation_product_bound G c α (fun f => F (G.deriv_adjoint_exponential f)) (supported_monomial_degree_bound V χ) (K.ι s) = paired_representation_product_bound G c α F (supported_monomial_degree_bound V χ) (K.ι (K.d s)) + paired_representation_product_bound G c α F (mollify_support_and_fderiv G χ) (K.ι s) := by
  have t0 := supported_on_representation H K cont_diff_at_smul_fderiv_apply sub (supported_on_monomial h) s
  have t1 := supported_on_representation H K cont_diff_at_smul_fderiv_apply sub (supported_on_monomial h) (K.d s)
  have t2 := supported_on_representation H K cont_diff_at_smul_fderiv_apply sub (supported_on_mollify (G := G) h) s
  have e : (G.deriv_adjoint_exponential fun z => supported_monomial_degree_bound V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => supported_monomial_degree_bound V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => mollify_support_and_fderiv G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := representation_derivative_compatibility H K cont_diff_at_smul_fderiv_apply s (sub hy)
      rw [mollify_derivative_formula H h r.1, ← r.2]
      rfl
    · rw [(supported_on_adjoint_derivative H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold paired_representation_product_bound
  rw [← ext_add]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.deriv_adjoint_exponential fun z => supported_monomial_degree_bound V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem local_section_operator_identity {m : ℕ} {c : Fin m → AnalyticLocalSection n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (blo_104 : local_section_operator_compatibility K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = paired_representation_product_bound G (c l) (supported_monomial_degree_bound V (χ l)) (mollify_at κ (1 / ((k : ℝ) + 1))) (supported_monomial_degree_bound V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [blo_104, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end ProjectiveVarieties_1.centralizes_rational_vector.weighted_index_family

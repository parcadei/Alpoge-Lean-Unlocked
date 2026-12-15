import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.TaggedMatrixPreservation_M68081
import P.AnalyticOnNhdOfDifferentiableOn_M11525

namespace complex_coordinate_families_condition.TaylorCoefficient

open PairedCoreHypotheses Matrix Complex Filter Topology Polynomial
open TupleClosureAxioms (complex_coordinate_relation)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem projective_equiv_symm {x y : ι → ℂ} (h : complex_coordinate_relation x y) : complex_coordinate_relation y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem projective_equiv_trans_1 {x y z : ι → ℂ} (h : complex_coordinate_relation x y) (k : complex_coordinate_relation y z) : complex_coordinate_relation x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem normalize_eq_of_projective_equiv {x y : ι → ℂ} (h : complex_coordinate_relation x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem exists_analytic_projective_left_inverse (h : TaggedMatrixPreservation π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have prepend_two_weights : AnalyticAt ℂ f z₀ :=
    ComplexArithmetic.K.analytic_on_nhd_of_differentiable_on_1 isOpen_univ h.diff.differentiableOn z₀ trivial
  have definable_formula_forall_of_reindex : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 prepend_two_weights i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (definable_formula_forall_of_reindex.inv hi).smul prepend_two_weights
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [definable_formula_forall_of_reindex.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (definable_formula_forall_of_reindex.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.scalar_eq_zero_of_tangent_relation z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have galois_integral_label : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have inst_normalized_inverse_data_linear : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have extension_set_of_finset : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := galois_integral_label.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, extension_set_of_finset.localInverse inst_normalized_inverse_data_linear n0 ∘ L, hi, ?_, ?_⟩
  · have := (extension_set_of_finset.to_localInverse inst_normalized_inverse_data_linear n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (extension_set_of_finset.hasStrictFDerivAt' inst_normalized_inverse_data_linear n0).eventually_left_inverse
    subst hch
    exact this

theorem TaggedMatrixPreservation.geometric_reduction_of_scalar_tower (h : TaggedMatrixPreservation π f) : stable_submodule π := by
  obtain ⟨i, G, -, -, e⟩ := exists_analytic_projective_left_inverse h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [normalize_eq_of_projective_equiv ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end complex_coordinate_families_condition.TaylorCoefficient

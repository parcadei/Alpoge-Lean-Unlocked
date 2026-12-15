import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.ExistsPolynomialRelationOfPeriodic_M91404
import P.ExistsLocalQuotientOnBall_M20229
import P.CountablePreimageOfFinite_M40906
import P.ExistsFinitePointwiseStabilizerWitness_M16361

namespace finite_place_sum.ThetaLevelHypotheses

open complex_coordinate_families_condition complex_coordinate_families_condition.B.G
open int_106 PairedCoreHypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry
open TupleClosureAxioms (complex_coordinate_relation)
variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ WittCoordinateLift A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : WittCoordinateLift A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem coordinate_ratios_eq {x y : ι → ℂ} (h : complex_coordinate_relation x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem coordinate_ne_zero_iff {x y : ι → ℂ} (h : complex_coordinate_relation x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem positive_coordinate_scaling (k : AbelianUniformizationCondition t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : TaylorCoefficient.TaggedMatrixPreservation π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : WittCoordinateLift A σ, ⊤ ≤ Q.derivation_compatibility_of_realizations ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.derivation_compatibility_of_realizations V (t r)) P = 0 := by
  classical
  have mollify_support_and_fderiv : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have transfer_definable_iff_from_distinguished_model : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp mollify_support_and_fderiv) i
  have ana_103 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    ComplexArithmetic.K.analytic_on_nhd_of_differentiable_on_1 isOpen_univ (transfer_definable_iff_from_distinguished_model i).differentiableOn a trivial
  obtain ⟨C, hC, eve_101⟩ := exists_compact_cover_of_span_eq_top s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).derivation_compatibility_of_realizations V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).derivation_compatibility_of_realizations V (t r)) P = 0 := fun p => by
    refine exists_polynomial_relation_of_periodic (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact noetherian_quotient_of_analytic (ana_103 p.1) (ana_103 p.2)
      | some r => exact noetherian_section_evaluation k (t r)
    · obtain ⟨y, hy, m⟩ := eve_101 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, coordinate_ratios_eq b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, coordinate_ratios_eq b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (ana_103 i z).continuousAt.div (ana_103 j z).continuousAt ((coordinate_ne_zero_iff b j).1 n)
  | some r => exact ((k.integral_of_derivation_valuation_bounds V (t r)).2.differentiableAt ((k.integral_of_derivation_valuation_bounds V (t r)).1.mem_nhds hQ)).continuousAt

theorem uniformization_compatibility_of_spanning_kernel (k : AbelianUniformizationCondition t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : TaylorCoefficient.TaggedMatrixPreservation π f)
    (e' : TaylorCoefficient.TaggedMatrixPreservation π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → complex_coordinate_relation (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, WittCoordinateLift.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := positive_coordinate_scaling k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := analytic_tagged_matrix_constraint e' (m.comp (κ.comp ((WittCoordinateLift.map A _ c').comp u)))
    (τ := fun z r => ev (u z).derivation_compatibility_of_realizations V (t r)) (analyticAt_pi_iff.2 fun j =>
      ComplexArithmetic.K.analytic_on_nhd_of_differentiable_on_1 (k.integral_of_derivation_valuation_bounds V (t j)).1 (k.integral_of_derivation_valuation_bounds V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.integral_of_derivation_valuation_bounds V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := AnalyticGeometry.map_witt_eval_1 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.exists_theta_mem_mul_with_smul_identity (κ (WittCoordinateLift.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (coordinate_ne_zero_iff p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (WittCoordinateLift.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (coordinate_ratios_eq p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : WittCoordinateLift.map A _ c' (u x) = Q := by
    rw [← hx, ring_hom_comp_compatible (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply WittCoordinateLift.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.derivation_compatibility_of_realizations = _
    simp
  rw [← this]
  rfl

end finite_place_sum.ThetaLevelHypotheses

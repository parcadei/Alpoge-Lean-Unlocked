import P.ExistsUniformValuationBoundOfIsAlgebra_M74371

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.BasedComparisonFamily
open TorsionPoints_1 Polynomial
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem embedding_conjugation_apply (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem decomposition_coeff_scale {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [embedding_conjugation_apply, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Equ_100} (hK : ∀ x : K, e x ∈ k) (σ : ThetaLevelHypotheses k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := decomposition_coeff_scale e (by rw [embedding_conjugation_apply]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := decomposition_coeff_scale e (by rw [embedding_conjugation_apply]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := decomposition_coeff_scale e (by simp [embedding_conjugation_apply])
  map_add' x y := decomposition_coeff_scale e (by simp [embedding_conjugation_apply])
  commutes' c := decomposition_coeff_scale e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem theta_level_apply_eq {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Equ_100} (hK : ∀ x : K, e x ∈ k) (σ : ThetaLevelHypotheses k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Equ_100} (hK : ∀ x : K, e x ∈ k) :
    ThetaLevelHypotheses k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => decomposition_coeff_scale e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, theta_level_apply_eq, theta_level_apply_eq, theta_level_apply_eq]
    exact decomposition_coeff_scale e (by rw [embedding_conjugation_apply, embedding_conjugation_apply]; rfl)

theorem embedding_restriction_apply {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Equ_100} (hK : ∀ x : K, e x ∈ k) (σ : ThetaLevelHypotheses k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := embedding_conjugation_apply e _ _

end TorsionPoints_1.P.BasedComparisonFamily

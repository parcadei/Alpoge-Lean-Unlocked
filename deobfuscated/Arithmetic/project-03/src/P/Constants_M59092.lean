module
public import P.ExistsSectionDerivativeMatrix_M69096
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace affine_generators_exist

private def constants_1 {k : Type} [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) :
    k →+* Γ(V.X, U.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ U.1 le_top).hom

private theorem affine_constants_finite_type {k : Type} [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) :
    (constants_1 V U).FiniteType := by
  have h : (V.toBase.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType V.toBase inferInstance
      ⟨⊤, isAffineOpen_top _⟩ U le_top
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)

private theorem germ_to_function_field_comp_constants {k : Type} [Field k] (V : ProperIntegralVariety k)
    (U : V.X.affineOpens) [Nonempty U.1] :
    (V.X.germToFunctionField U.1).hom.comp (constants_1 V U) = algebraMap k V.K := by
  rw [V.algebraMap_eq, constants_1, ← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res]
  rfl

end affine_generators_exist

open affine_generators_exist in
theorem exists_affine_generators : affine_generators_exist := by
  intro k _ V U ⟨x, hx⟩
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  let _ : Algebra k Γ(V.X, U.1) := (constants_1 V U).toAlgebra
  have hft : Algebra.FiniteType k Γ(V.X, U.1) := affine_constants_finite_type V U
  obtain ⟨s, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let φ : Γ(V.X, U.1) →ₐ[k] V.K :=
    { (V.X.germToFunctionField U.1).hom with
      commutes' := fun c => congrArg (· c) (germ_to_function_field_comp_constants V U) }
  refine ⟨s, fun i => φ (F (MvPolynomial.X i)), fun f => ?_⟩
  rw [← mem_germ_range_iff U.2, Algebra.adjoin_range_eq_range_aeval]
  have hFa : F = MvPolynomial.aeval fun i => F (MvPolynomial.X i) :=
    MvPolynomial.algHom_ext fun i => by simp
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := hF a
    refine ⟨p, ?_⟩
    change MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p = φ (F p)
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]
  · rintro ⟨p, rfl⟩
    refine ⟨F p, ?_⟩
    change φ (F p) = MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]

end w_arith.MonotoneChainCompleteness

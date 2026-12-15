module
public import P.SectionsAlgebra_M77610

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry TensorProduct

private lemma trdeg_tensor_product_le {F K B : Type} [Field F] [Field K] [Algebra F K] [CommRing B]
    [IsDomain B] [Algebra F B] [IsDomain (K ⊗[F] B)] :
    Algebra.trdeg K (K ⊗[F] B) ≤ Algebra.trdeg F B := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F B
  have halg := hx.isAlgebraic
  let f : B →ₐ[F] K ⊗[F] B := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective F K)
  let S := Algebra.adjoin K (Set.range fun i => (1 : K) ⊗ₜ[F] x i)
  have hle : (Algebra.adjoin F (Set.range x)).map f ≤ S.restrictScalars F := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    simp only [f, Algebra.TensorProduct.includeRight_apply]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hmem : ∀ c : Algebra.adjoin F (Set.range x), f (c : B) ∈ S := fun c =>
    hle (Subalgebra.mem_map.mpr ⟨(c : B), c.2, rfl⟩)
  let φ : Algebra.adjoin F (Set.range x) →+* S :=
    { toFun := fun c => ⟨f (c : B), hmem c⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f (a : B) (b : B))
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f (a : B) (b : B)) }
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have key : ∀ b : B, IsAlgebraic S ((1 : K) ⊗ₜ[F] b) := by
    intro b
    obtain ⟨p, hp, hpb⟩ := halg.isAlgebraic b
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
    have : Polynomial.aeval ((1 : K) ⊗ₜ[F] b) (p.map φ) = f (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def,
        ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      rfl
    rw [this, hpb, map_zero]
  have szp_100 : Algebra.IsAlgebraic S (K ⊗[F] B) := by
    constructor
    intro p
    induction p using TensorProduct.inductionOn with
    | tmul c b =>
      have : c ⊗ₜ[F] b = algebraMap S (K ⊗[F] B) (algebraMap K S c) * ((1 : K) ⊗ₜ[F] b) := by
        rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp
      rw [this]
      exact (isAlgebraic_algebraMap _).mul (key b)
    | add p q hp hq => exact hp.add hq
  calc Algebra.trdeg K (K ⊗[F] B) ≤ Cardinal.mk (Set.range fun i => (1 : K) ⊗ₜ[F] x i) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K _
    _ ≤ Cardinal.mk ι := Cardinal.mk_range_le
    _ = Algebra.trdeg F B := hx.cardinalMk_eq_trdeg

private def abelian_open_section_map {F : Type} [Field F] (A : AbelianVariety_1 F) (W : A.toOver.left.Opens)
    [Nonempty W] :
    letI := A.sections_algebra W
    Γ(A.toOver.left, W) →ₐ[F] A.coordinate_field_of_two_families :=
  letI := A.sections_algebra W
  { (A.toOver.left.germToFunctionField W).hom with
    commutes' := fun a => by
      change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
        A.toOver.left.presheaf.map (homOfLE le_top).op ≫
          A.toOver.left.germToFunctionField W).hom a = _
      rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
      rfl }

theorem scheme_morphism_of_scheme_conditions : scheme_morphism_condition := by
  intro h_loc_13632 hdim F _ A σ W hW h_analytic_53
  let := σ.toAlgebra
  let := A.sections_algebra W
  have := h_loc_13632 F A σ W hW h_analytic_53
  have hinj : Function.Injective (abelian_open_section_map A W) :=
    A.toOver.left.germToFunctionField_injective W
  have : IsDomain Γ(A.toOver.left, W) := hinj.isDomain (abelian_open_section_map A W).toRingHom
  calc Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ Algebra.trdeg F Γ(A.toOver.left, W) :=
        trdeg_tensor_product_le
    _ ≤ Algebra.trdeg F A.coordinate_field_of_two_families := trdeg_le_of_injective _ hinj
    _ ≤ A.dim := hdim F A

end w_arith.AbelianHeights_1

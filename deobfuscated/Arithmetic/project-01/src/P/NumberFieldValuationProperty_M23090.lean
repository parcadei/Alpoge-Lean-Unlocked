module
public import P.NumberFieldFiniteSetCondition_M72842

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition
open CategoryTheory AlgebraicGeometry NumberField TensorProduct

section Tensor
variable {R L B K : Type} [CommRing R] [Field L] [CommRing B] [Field K] [Algebra R L] [Algebra R B] [Algebra L K]

def tensor_product_ring_hom (ι : B →+* K) (hι : ∀ r, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) :
    L ⊗[R] B →+* K :=
  letI : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ algebraMap L K with commutes' := fun _ => rfl } : L →ₐ[R] K)
    ({ ι with commutes' := hι } : B →ₐ[R] K)).toRingHom

private lemma algebra_equivalence_apply_mul (ι : B →+* K) (hι) (c : L)
    (b : B) : tensor_product_ring_hom (L := L) ι hι (c ⊗ₜ[R] b) = algebraMap L K c * ι b := by
  simp [tensor_product_ring_hom]

private lemma induced_algebra_map_injective [IsFractionRing R L] (ι : B →+* K)
    (hι : ∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) (hinj : Function.Injective ι) :
    Function.Injective (tensor_product_ring_hom (L := L) ι hι) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨m, b, rfl⟩ := exists_localization_pure_tensor (R := L) (nonZeroDivisors R) t
  rw [algebra_equivalence_apply_mul] at ht
  have hu : IsLocalization.mk' L (1 : R) m ≠ 0 := by
    intro h0
    have := IsLocalization.mk'_spec L (1 : R) m
    rw [h0, zero_mul] at this
    exact zero_ne_one (this.trans (map_one _))
  have hb : ι b = 0 := by
    rcases mul_eq_zero.mp ht with h | h
    · exact absurd ((map_eq_zero _).mp h) hu
    · exact h
  rw [(map_eq_zero_iff ι hinj).mp hb, TensorProduct.tmul_zero]

end Tensor

private lemma germ_pullback_eq_algebra_map_1 {L : Type} [Field L] (A : AbelianVariety_1 L) (V : A.toOver.left.Opens)
    (hξ : genericPoint A.toOver.left ∈ V) (e) (c : Γ(Spec (.of L), ⊤)) :
    A.toOver.left.presheaf.germ V _ hξ (A.toOver.hom.appLE ⊤ V e c) =
      algebraMap L A.coordinate_field_of_two_families ((Scheme.ΓSpecIso (.of L)).hom c) := by
  show _ = A.toOver.left.germToFunctionField ⊤
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of L)).inv ((Scheme.ΓSpecIso (.of L)).hom c)))
  rw [Iso.hom_inv_id_apply, Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

public theorem number_field_valuation_property_4 : number_field_valuation_condition_78 := by
  classical
  intro hC L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR hL
  obtain ⟨x₀⟩ := (inferInstance : Nonempty A.toOver.left)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    A.toOver.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  haveI : Nonempty V := ⟨⟨x₀, hxV⟩⟩
  have hξ : genericPoint A.toOver.left ∈ V :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff V.isOpen).mpr ⟨x₀, trivial, hxV⟩
  have h_ne_50 : V ≤ A.toOver.hom ⁻¹ᵁ ⊤ := le_top
  have hft := A.toOver.hom.finiteType_appLE (isAffineOpen_top (Spec (.of L))) hV h_ne_50
  letI := (A.toOver.hom.appLE ⊤ V h_ne_50).hom.toAlgebra
  obtain ⟨s, hs⟩ := hft.out
  obtain ⟨B, _, _, ι, eval2_smul_of_is_homogeneous, hinj, hι, h_loc_17866, hF⟩ :=
    hC L R A.coordinate_field_of_two_families S O hO hR hL (s.image (A.toOver.left.germToFunctionField V))
  haveI : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (M := S) R L
  let ψ := tensor_product_ring_hom (L := L) ι hι
  have hψ : Function.Injective ψ := induced_algebra_map_injective ι hι hinj
  have hrange : ∀ t : Γ(A.toOver.left, V), A.toOver.left.presheaf.germ V _ hξ t ∈ ψ.range := by
    intro t
    have ht : t ∈ (⊤ : Subalgebra Γ(Spec (.of L), ⊤) Γ(A.toOver.left, V)) := trivial
    rw [← hs] at ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, hc, b, hb⟩ := hF _ (Finset.mem_image_of_mem _ hx)
      refine ⟨c⁻¹ ⊗ₜ[R] b, ?_⟩
      rw [algebra_equivalence_apply_mul, ← hb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    | algebraMap c =>
      refine ⟨(Scheme.ΓSpecIso (.of L)).hom c ⊗ₜ[R] 1, ?_⟩
      rw [algebra_equivalence_apply_mul, map_one, mul_one]
      exact (germ_pullback_eq_algebra_map_1 A V hξ h_ne_50 c).symm
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hψ (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let ρ : Γ(A.toOver.left, V) →+* L ⊗[R] B :=
    e.symm.toRingHom.comp ((A.toOver.left.presheaf.germ V _ hξ).hom.codRestrict ψ.range hrange)
  have hρ : ∀ t, ψ (ρ t) = A.toOver.left.presheaf.germ V _ hξ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply _)
  let y := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hy : Smooth y := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr eval2_smul_of_is_homogeneous)
  let j := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* L ⊗[R] B))
  let y' := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[R] B))
  have hpb : IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R L B)).flip
  let φ := Spec.map (CommRingCat.ofHom ρ) ≫ hV.fromSpec
  have hφ : φ ≫ A.toOver.hom = y' := by
    have k := IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top (Spec (.of L))) hV h_ne_50
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at k
    simp only [φ, Category.assoc]
    rw [← k, ← Spec.map_comp_assoc, ← Spec.map_comp]
    congr 1
    ext c
    apply hψ
    change ψ (ρ _) = ψ (c ⊗ₜ[R] 1)
    rw [hρ]
    exact (germ_pullback_eq_algebra_map_1 A V hξ h_ne_50 ((Scheme.ΓSpecIso (.of L)).inv c)).trans
      (by rw [algebra_equivalence_apply_mul, map_one, mul_one]; simp)
  obtain ⟨f, ⟨-, hf⟩, -⟩ := hN (Spec (.of B)) (Spec (.of (L ⊗[R] B))) y y' j hy hpb φ hφ
  let ι' : B →+* O := ι.codRestrict O h_loc_17866
  refine ⟨Spec.map (CommRingCat.ofHom ι') ≫ f, ?_⟩
  have h1 : CommRingCat.ofHom ι' ≫ CommRingCat.ofHom O.val.toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* L ⊗[R] B) ≫
        CommRingCat.ofHom ψ := by
    ext b
    change ι b = ψ (1 ⊗ₜ[R] b)
    rw [algebra_equivalence_apply_mul, map_one, one_mul]
  have h2 : CommRingCat.ofHom ρ ≫ CommRingCat.ofHom ψ = A.toOver.left.presheaf.germ V _ hξ := by
    ext t
    exact hρ t
  rw [← Spec.map_comp_assoc, h1, Spec.map_comp, Category.assoc, hf,
    ← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk hV hξ]
  simp only [φ, IsAffineOpen.fromSpecStalk, ← h2, Spec.map_comp, Category.assoc]

end w_arith.AbelianHeights_1.Neron_1.equivariant_family_dedekind_prime_condition

import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.ExistsSubquotientOrderHom_M74613
import P.DisjointAverageNormDistBounds_M69450

namespace PairedCoreHypotheses

open int_106 CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace labelled_configuration_relation

variable {K : Equ_100}

theorem reduced_tensor_algebraic_numbers (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L Alg_100) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMap_1 (algebraMap K Alg_100)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := reduced_tensor_algebraic_numbers (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L Alg_100).hom

instance : Flat (specMap_1 (algebraMap K Alg_100)) := inferInstance

instance : Surjective (specMap_1 (algebraMap K Alg_100)) := inferInstance

theorem exists_action_comp_embedding {Ω : Type} [Field Ω] {e e' : Alg_100 →+* Ω}
    (h : e.comp (algebraMap K Alg_100) = e'.comp (algebraMap K Alg_100)) :
    ∃ g : compatible_group_actions K, e.comp (g.1 : Alg_100 →+* Alg_100) = e' := by
  let _ : Algebra Alg_100 Ω := e.toAlgebra
  let φ : Alg_100 →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' Alg_100).toRingEquiv, fun z hz => (φ.restrictNormal' Alg_100).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes Alg_100 x⟩

variable {A B : Abe_100 K} {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B}

theorem derivation_compatibility_eq (h : EquivariantAbelianHom φ) (g : compatible_group_actions K) : maximal_valuation_difference.exists_ring_maps_with_nilpotent_images A g ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h.alg = maximal_valuation_difference.derivation_compatibility_of_realizations h.alg :=
  maximal_valuation_difference.algebraic_over_generated_field_1 ((maximal_valuation_difference.pullback_point_comp_structure h.alg rfl).trans (maximal_valuation_difference.lefschetz_map_comp_structure h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, maximal_valuation_difference.galois_action_point_map h.alg rfl, maximal_valuation_difference.derivation_compatibility_natural, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem tag_map_of_disjoint_indices (h : EquivariantAbelianHom φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ maximal_valuation_difference.disjoint_average_norm_dist_bounds A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h.alg = b ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMap_1 e₁ = _ at h₁
  change specMap_1 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := exists_action_comp_embedding (K := K) (e := e₁) (e' := e₂) (by
    have : specMap_1 (e₁.comp (algebraMap K Alg_100)) = specMap_1 (e₂.comp (algebraMap K Alg_100)) := by
      rw [← exists_dvd_of_box_dimension.spec_map_comp_2, ← exists_dvd_of_box_dimension.spec_map_comp_2, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ maximal_valuation_difference.exists_ring_maps_with_nilpotent_images A g := pullback.hom_ext
    (by rw [maximal_valuation_difference.exists_ring_maps_with_nilpotent_images, Category.assoc, pullback.lift_fst, e])
    (by rw [maximal_valuation_difference.exists_ring_maps_with_nilpotent_images, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      exists_dvd_of_box_dimension.spec_map_comp_2])
  rw [this, Category.assoc, derivation_compatibility_eq h]

theorem lift_unique_1 {u v : A.X ⟶ B.X} (h : ∀ P : TranslatedThresholdFamily A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMap_1 (algebraMap K Alg_100)))]
  refine maximal_valuation_difference.algebraic_over_generated_field_1 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [maximal_valuation_difference.pullback_lift_fst_assoc, maximal_valuation_difference.pullback_lift_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_morphism_of_equivariant_abelian_hom (h : EquivariantAbelianHom φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (specMap_1 (algebraMap K Alg_100))
  have : IsLocallyNoetherian (maximal_valuation_difference.disjoint_average_norm_dist_bounds A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (specMap_1 (algebraMap K Alg_100)))
  have k : pullback.fst p p ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h.alg = pullback.snd p p ≫ maximal_valuation_difference.derivation_compatibility_of_realizations h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact tag_map_of_disjoint_indices h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, maximal_valuation_difference.lefschetz_map_comp_structure, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (maximal_valuation_difference.derivation_compatibility_of_realizations h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = maximal_valuation_difference.derivation_compatibility_of_realizations h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, maximal_valuation_difference.lefschetz_map_comp_structure, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations ≫ f
  rw [← maximal_valuation_difference.derivation_compatibility_natural h.alg, ← hf, maximal_valuation_difference.pullback_lift_fst_assoc]

end labelled_configuration_relation

end PairedCoreHypotheses

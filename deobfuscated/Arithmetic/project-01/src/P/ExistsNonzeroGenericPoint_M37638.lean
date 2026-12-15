import P.WittLiftCompStructureMap_M18501

namespace PairedCoreHypotheses

open NumberField int_106 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : Equ_100}

theorem exists_nonzero_generic_point {A : Abe_100 K} (P : TranslatedThresholdFamily A) :
    ∃ S : Finset Alg_100, ∀ g : compatible_group_actions K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Alg_100)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.derivation_compatibility_of_realizations x))
  have hr : Set.range P.derivation_compatibility_of_realizations ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.derivation_compatibility_of_realizations hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.derivation_compatibility_of_realizations := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K Alg_100) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact exists_dvd_of_box_dimension.witt_lift_comp_structure_map P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => WittCoordinateLift.ext ?_⟩
  show specMap_1 (g.1 : Alg_100 →+* Alg_100) ≫ P.derivation_compatibility_of_realizations = _
  rw [← e, ← Category.assoc, specMap_1, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y := congrArg (fun f : CommRingCat.of K ⟶ .of Alg_100 => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end PairedCoreHypotheses

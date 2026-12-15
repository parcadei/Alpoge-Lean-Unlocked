import P.FiberDegreeBounds_M00430

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace core_bound_condition_holds_1

open Limits

variable {K : Type} [Field K]

theorem generic_stalk_comp_structure (A : AbelianVariety_1 K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.coordinate_field_of_two_families)) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  rw [show CommRingCat.ofHom (algebraMap K A.coordinate_field_of_two_families) = (Scheme.ΓSpecIso (.of K)).inv ≫
    A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ from rfl, Iso.hom_inv_id_assoc]

theorem map_generic_point_of_surjective {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, hf.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec Y)


theorem map_generic_point_of_section {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (s : A.toOver ⟶ C.toOver) (hs : s ≫ p = 𝟙 _) :
    p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left := by
  apply map_generic_point_of_surjective
  intro y
  refine ⟨s.left y, ?_⟩
  change (s.left ≫ p.left) y = y
  rw [← Over.comp_left, hs]
  rfl

def function_field_pullback {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.toOver.left.functionField ⟶ C.toOver.left.functionField :=
  A.toOver.left.presheaf.stalkSpecializes (specializes_of_eq h) ≫ p.left.stalkMap _

theorem spec_pullback_comp_generic_point {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    Spec.map (function_field_pullback p h) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [function_field_pullback, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem function_field_pullback_algebra_map {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    CommRingCat.ofHom (algebraMap K A.coordinate_field_of_two_families) ≫ function_field_pullback p h =
      CommRingCat.ofHom (algebraMap K C.coordinate_field_of_two_families) := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← generic_stalk_comp_structure, ← generic_stalk_comp_structure, ← Category.assoc,
    spec_pullback_comp_generic_point, Category.assoc, Over.w p]

def coordinate_field_pullback {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left) :
    A.coordinate_field_of_two_families →ₐ[K] C.coordinate_field_of_two_families where
  toRingHom := (function_field_pullback p h).hom
  commutes' r := congrArg (fun f => f.hom r) (function_field_pullback_algebra_map p h)

theorem pullback_factors_through_subfield {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.coordinate_field_of_two_families) (hS : ∀ x, (function_field_pullback p h).hom x ∈ S) :
    Spec.map (CommRingCat.ofHom (algebraMap S C.coordinate_field_of_two_families)) ≫
      Spec.map (CommRingCat.ofHom ((function_field_pullback p h).hom.codRestrict S hS)) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) =
      C.toOver.left.fromSpecStalk (genericPoint C.toOver.left) ≫ p.left := by
  rw [← Spec.map_comp_assoc, ← spec_pullback_comp_generic_point p h]
  rfl

def induced_generic_morphism {A C : AbelianVariety_1 K} (p : C.toOver ⟶ A.toOver)
    (h : p.left (genericPoint C.toOver.left) = genericPoint A.toOver.left)
    (S : IntermediateField K C.coordinate_field_of_two_families) (hS : ∀ x, (function_field_pullback p h).hom x ∈ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) ⟶ A.toOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom
      ((function_field_pullback p h).hom.codRestrict S hS)) ≫
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) (by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap K S))
      rw [Category.assoc, generic_stalk_comp_structure, ← Spec.map_comp]
      congr 1
      ext r
      exact (coordinate_field_pullback p h).commutes r)

end core_bound_condition_holds_1

theorem core_bound_condition_holds_1 : admissibility_bound_condition := by
  intro hG K _ A B C p q hpq
  have hfst : inv (lift p q) ≫ p = fst A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_fst]
  have hsnd : inv (lift p q) ≫ q = snd A.toOver B.toOver := by
    rw [IsIso.inv_comp_eq, lift_snd]
  have hA := core_bound_condition_holds_1.map_generic_point_of_section p
    (lift (𝟙 A.toOver) (toUnit A.toOver ≫ MonObj.one) ≫ inv (lift p q))
    (by rw [Category.assoc, hfst, lift_fst])
  have hB := core_bound_condition_holds_1.map_generic_point_of_section q
    (lift (toUnit B.toOver ≫ MonObj.one) (𝟙 B.toOver) ≫ inv (lift p q))
    (by rw [Category.assoc, hsnd, lift_snd])
  refine ⟨core_bound_condition_holds_1.coordinate_field_pullback p hA, core_bound_condition_holds_1.coordinate_field_pullback q hB, ?_⟩
  set S := IntermediateField.adjoin K (Set.range (core_bound_condition_holds_1.coordinate_field_pullback p hA) ∪
    Set.range (core_bound_condition_holds_1.coordinate_field_pullback q hB))
  have hSA : ∀ x, (core_bound_condition_holds_1.function_field_pullback p hA).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inl ⟨x, rfl⟩)
  have hSB : ∀ x, (core_bound_condition_holds_1.function_field_pullback q hB).hom x ∈ S :=
    fun x => IntermediateField.subset_adjoin K _ (Or.inr ⟨x, rfl⟩)
  let a := core_bound_condition_holds_1.induced_generic_morphism p hA S hSA
  let b := core_bound_condition_holds_1.induced_generic_morphism q hB S hSB
  let g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.coordinate_field_of_two_families))) ⟶ C.toOver :=
    Over.homMk (C.toOver.left.fromSpecStalk (genericPoint _))
      (core_bound_condition_holds_1.generic_stalk_comp_structure C)
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K C.coordinate_field_of_two_families))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K S))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S C.coordinate_field_of_two_families))) (by
      exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K S))
        (CommRingCat.ofHom (algebraMap S C.coordinate_field_of_two_families))).symm)
  have key : e ≫ lift a b ≫ inv (lift p q) = g := by
    rw [← cancel_mono (lift p q), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      apply Over.OverMorphism.ext
      exact core_bound_condition_holds_1.pullback_factors_through_subfield p hA S hSA
    · simp only [Category.assoc, lift_snd]
      apply Over.OverMorphism.ext
      exact core_bound_condition_holds_1.pullback_factors_through_subfield q hB S hSB
  have hsurj := hG C.toOver.left S (algebraMap S C.coordinate_field_of_two_families)
    (lift a b ≫ inv (lift p q)).left (congrArg CommaMorphism.left key)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.2

end w_arith.AbelianHeights_1.WeierstrassModelHeights

import Mathlib
import R.IterateIdealSucc_M70167
import R.FormallyEtalePolynomialExtension_M74618
import R.MemSupportComapOfMemSupport_M17658

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

theorem open_le_preimage_top (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    U ≤ p ⁻¹ᵁ ⊤ := by
  intro _ _
  trivial

noncomputable def base_to_sections_map_1 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_le_preimage_top k p U)).hom

theorem sections_map_eq (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    base_to_sections_map_1 k p U =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_le_preimage_top k p U)).hom :=
  rfl

theorem base_to_sections_restrict (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.comp (base_to_sections_map_1 k p U) =
      base_to_sections_map_1 k p V := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_le_preimage_top k p U)) ≫
      X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ V (open_le_preimage_top k p V) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  rw [sections_map_eq k p U, sections_map_eq k p V, ← CommRingCat.hom_comp, key]

theorem restrict_base_scalar (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) (a : k) :
    (X.presheaf.map (homOfLE h).op).hom (base_to_sections_map_1 k p U a) =
      base_to_sections_map_1 k p V a :=
  DFunLike.congr_fun (base_to_sections_restrict k p h) a

@[reducible] noncomputable def sections_algebra (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  (base_to_sections_map_1 k p U).toAlgebra

theorem algebra_map_sections_eq (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    @algebraMap k Γ(X, U) _ _ (sections_algebra k p U) = base_to_sections_map_1 k p U :=
  rfl

theorem basic_open_algebra_map_compatible (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (f : Γ(X, U))
    [Algebra k Γ(X, U)] [Algebra k Γ(X, X.basicOpen f)]
    [Algebra Γ(X, U) Γ(X, X.basicOpen f)]
    (hU : algebraMap k Γ(X, U) = base_to_sections_map_1 k p U)
    (hV : algebraMap k Γ(X, X.basicOpen f) = base_to_sections_map_1 k p (X.basicOpen f))
    (hres : algebraMap Γ(X, U) Γ(X, X.basicOpen f) =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) :
    IsScalarTower k Γ(X, U) Γ(X, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [hV, hres, hU, restrict_base_scalar]

theorem finite_type_affine_sections (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = base_to_sections_map_1 k p U.1) :
    Algebra.FiniteType k Γ(X, U.1) := by
  have hft : (p.appLE ⊤ U.1 (open_le_preimage_top k p U.1)).hom.FiniteType := by
    apply Scheme.Hom.finiteType_appLE p (isAffineOpen_top _) U.2
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
  have hsurj : Function.Surjective ⇑(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, DFunLike.congr_fun hcomp y⟩
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hsurj
  have hst : (base_to_sections_map_1 k p U.1).FiniteType := by
    rw [sections_map_eq, CommRingCat.hom_comp]
    exact hft.comp hiso
  have hinst : ‹Algebra k Γ(X, U.1)› = (base_to_sections_map_1 k p U.1).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => DFunLike.congr_fun h r
  rw [hinst]
  exact hst

theorem is_noetherian_of_affine_sections (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = base_to_sections_map_1 k p U.1) :
    IsNoetherianRing Γ(X, U.1) := by
  have : Algebra.FiniteType k Γ(X, U.1) := finite_type_affine_sections k p U h
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)

theorem affine_sections_module_property (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (U : X.affineOpens) [Algebra k Γ(X, U.1)]
    (h : algebraMap k Γ(X, U.1) = base_to_sections_map_1 k p U.1) :
    Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := by
  have : Algebra.FiniteType k Γ(X, U.1) := finite_type_affine_sections k p U h
  have : IsNoetherianRing Γ(X, U.1) := is_noetherian_of_affine_sections k p U h
  have : Module.Finite Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := inferInstance
  exact Module.finitePresentation_of_finite ..

private theorem ideal_map_basic_open (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@relative_ideal_transform_1 k _ _ _ (sections_algebra k p U.1) (I.ideal U)) =
        @relative_ideal_transform_1 k _ _ _ (sections_algebra k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  let derivation_relation_of_algebraicity : Algebra k Γ(X, U.1) := sections_algebra k p U.1
  let h_loc_25023 : Algebra k Γ(X, X.basicOpen f) := sections_algebra k p (X.basicOpen f)
  let h_loc_14530 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have h_loc_3154 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    basic_open_algebra_map_compatible k p U.1 f rfl rfl rfl
  have hloc : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have hfp : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    affine_sections_module_property k p U rfl
  have hI : Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have key := relative_transform_base_change (k := k) (S' := Γ(X, X.basicOpen f)) f (I.ideal U)
  exact key.trans (congrArg (@relative_ideal_transform_1 k _ Γ(X, X.basicOpen f) _ h_loc_25023) hI)

noncomputable def relative_differential_ideal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := @relative_ideal_transform_1 k _ _ _ (sections_algebra k p U.1) (I.ideal U)
  map_ideal_basicOpen := ideal_map_basic_open k p I

@[simp] theorem differential_ideal_sections (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (relative_differential_ideal k p I).ideal U = @relative_ideal_transform_1 k _ _ _ (sections_algebra k p U.1) (I.ideal U) :=
  rfl

theorem le_relative_differential_ideal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    I ≤ relative_differential_ideal k p I := by
  have h : ∀ U : X.affineOpens, I.ideal U ≤ (relative_differential_ideal k p I).ideal U := by
    intro U
    exact @ideal_le_enlargement k _ _ _ (sections_algebra k p U.1) (I.ideal U)
  exact h

theorem relative_differential_ideal_monotone (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    Monotone (relative_differential_ideal k p) := by
  intro I J h
  have key : ∀ U : X.affineOpens,
      (relative_differential_ideal k p I).ideal U ≤ (relative_differential_ideal k p J).ideal U := by
    intro U
    have hU : I.ideal U ≤ J.ideal U := h U
    rw [differential_ideal_sections, differential_ideal_sections]
    exact @relative_transform_mono k _ _ _ (sections_algebra k p U.1) _ _ hU
  exact key

theorem differential_ideal_mul_le (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I J : X.IdealSheafData) :
    relative_differential_ideal k p (I * J) ≤ I * relative_differential_ideal k p J ⊔ J * relative_differential_ideal k p I := by
  have h : ∀ U : X.affineOpens,
      (relative_differential_ideal k p (I * J)).ideal U ≤
        (I * relative_differential_ideal k p J ⊔ J * relative_differential_ideal k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have key := @relative_transform_mul_le k _ Γ(X, U.1) _ (sections_algebra k p U.1)
      (I.ideal U) (J.ideal U)
    have h1 : (relative_differential_ideal k p (I * J)).ideal U =
        @relative_ideal_transform_1 k _ _ _ (sections_algebra k p U.1) (I.ideal U * J.ideal U) := by
      rw [differential_ideal_sections, hmul]
    have h2 : @relative_ideal_transform_1 k _ _ _ (sections_algebra k p U.1) (I.ideal U) =
        (relative_differential_ideal k p I).ideal U := (differential_ideal_sections k p I U).symm
    have h3 : @relative_ideal_transform_1 k _ _ _ (sections_algebra k p U.1) (J.ideal U) =
        (relative_differential_ideal k p J).ideal U := (differential_ideal_sections k p J U).symm
    rw [h1]
    refine key.trans (sup_le ?_ ?_)
    · rw [h3, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_left U
    · rw [h2, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_right U
  exact h

theorem differential_ideal_pow_le (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) (n : ℕ) :
    relative_differential_ideal k p (I ^ (n + 1)) ≤ I ^ n * relative_differential_ideal k p I := by
  have key : ∀ U : X.affineOpens,
      (relative_differential_ideal k p (I ^ (n + 1))).ideal U ≤ (I ^ n * relative_differential_ideal k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have ten_101 : ∀ m : ℕ, (I ^ m).ideal U = I.ideal U ^ m := fun m =>
      congrFun (Scheme.IdealSheafData.ideal_pow I m) U
    rw [hmul, differential_ideal_sections, differential_ideal_sections, ten_101, ten_101]
    exact @relative_transform_pow_succ_le_1 k _ _ _ (sections_algebra k p U.1) (I.ideal U) n
  exact key

noncomputable def iterate_ideal_sheaf_1 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => relative_differential_ideal k p (iterate_ideal_sheaf_1 k p r I)

@[simp] theorem iterate_absolute_ideal_sheaf_zero (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) : iterate_ideal_sheaf_1 k p 0 I = I :=
  rfl

theorem iterate_differential_ideal_succ (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf_1 k p (r + 1) I = relative_differential_ideal k p (iterate_ideal_sheaf_1 k p r I) :=
  rfl

theorem iterate_ideal_sheaf_one (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    iterate_ideal_sheaf_1 k p 1 I = relative_differential_ideal k p I :=
  rfl

theorem iterate_ideal_sheaf_add (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r s : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf_1 k p (r + s) I =
      iterate_ideal_sheaf_1 k p r (iterate_ideal_sheaf_1 k p s I) := by
  induction r with
  | zero => rw [Nat.zero_add, iterate_absolute_ideal_sheaf_zero]
  | succ n ih =>
      rw [add_right_comm, iterate_differential_ideal_succ, iterate_differential_ideal_succ, ih]

@[simp] theorem iterate_ideal_sheaf_apply (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (iterate_ideal_sheaf_1 k p r I).ideal U =
      @iterate_ideal_operation k _ _ _ (sections_algebra k p U.1) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [iterate_absolute_ideal_sheaf_zero,
        @iterate_ideal_zero k _ _ _ (sections_algebra k p U.1) (I.ideal U)]
  | succ n ih =>
      rw [iterate_differential_ideal_succ, differential_ideal_sections, ih,
        @iterate_ideal_succ k _ _ _ (sections_algebra k p U.1) n (I.ideal U)]

theorem le_iterated_differential_ideal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    I ≤ iterate_ideal_sheaf_1 k p r I := by
  induction r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_differential_ideal_succ]
    exact le_trans ih (le_relative_differential_ideal k p (iterate_ideal_sheaf_1 k p n I))

theorem iterate_ideal_sheaf_mono_1 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) :
    Monotone (iterate_ideal_sheaf_1 k p r) := by
  induction r with
  | zero =>
    intro I J h
    exact h
  | succ n ih =>
    intro I J h
    rw [iterate_differential_ideal_succ, iterate_differential_ideal_succ]
    exact relative_differential_ideal_monotone k p (ih h)

end SchemeGeometry_7

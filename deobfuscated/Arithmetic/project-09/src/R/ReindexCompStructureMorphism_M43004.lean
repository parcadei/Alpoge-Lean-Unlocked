import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.SmoothRestriction_M20984
import R.SchemeHypothesis_M88821
import R.InclusionCompProjectionLeft_M08767
import R.AffineTargetData_M21731
import R.AffineCoordinateMap_M56705
import R.AnalyticAtMatrixOf_M30912
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem reindex_symm_comp_reindex {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem reindex_comp_reindex_symm {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def affine_space_reindex_iso {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := reindex_symm_comp_reindex e S
  inv_hom_id := reindex_comp_reindex_symm e S

@[simp]
theorem affine_reindex_iso_hom {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affine_space_reindex_iso e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem affine_reindex_iso_inv {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affine_space_reindex_iso e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem affine_space_reindex_over_base {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (affine_space_reindex_iso e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [affine_space_reindex_iso, AffineSpace.reindex]

theorem affine_reindex_structure_assoc {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (affine_space_reindex_iso e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, affine_space_reindex_over_base]

theorem reindex_comp_structure_morphism (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (affine_space_reindex_iso e (Spec (CommRingCat.of k))).hom ≫ structure_morphism_2 k m =
      structure_morphism_2 k n := by
  exact affine_space_reindex_over_base e (Spec (CommRingCat.of k))

theorem affine_reindex_field_structure_assoc (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (affine_space_reindex_iso e (Spec (CommRingCat.of k))).hom ≫ structure_morphism_2 k m ≫ g =
      structure_morphism_2 k n ≫ g := by
  rw [← Category.assoc, reindex_comp_structure_morphism]

def lifted_fin_sum_one_equiv (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def affine_extension_morphism {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AffineTargetData k Y p) (n : ℕ)
    (φ : G.base_scheme ≅ affine_space k (ULift.{u, 0} (Fin n))) :
    G.base_scheme ⟶ affine_space k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ sum_left_inclusion k n 1 ≫
    (affine_space_reindex_iso (lifted_fin_sum_one_equiv.{u} n) (Spec (CommRingCat.of k))).hom

theorem closed_immersion_affine_embedding {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AffineTargetData k Y p) (n : ℕ)
    (φ : G.base_scheme ≅ affine_space k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (affine_extension_morphism G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ sum_left_inclusion k n 1 ≫
        (affine_space_reindex_iso (lifted_fin_sum_one_equiv.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem affine_embedding_over_base {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : AffineTargetData k Y p) (n : ℕ)
    (φ : G.base_scheme ≅ affine_space k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n)) = G.structure_morphism_1) :
    affine_extension_morphism G n φ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin (n + 1))) =
      G.structure_morphism_1 := by
  have h : affine_extension_morphism G n φ =
      φ.hom ≫ sum_left_inclusion k n 1 ≫
        (affine_space_reindex_iso (lifted_fin_sum_one_equiv.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [reindex_comp_structure_morphism, comp_structure_morphism, hφ]

theorem relative_dimension_affine_space (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : AffineTargetData k Y p) (n : ℕ)
    (φ : G.base_scheme ≅ affine_space k (ULift.{u, 0} (Fin n))) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (n + 1))))
      (affine_extension_morphism G n φ) 1 := by
  have h1 : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (sum_left_inclusion k n 1) 1 := left_inclusion_codimension eval2_smul_of_is_homogeneous k n 1
  have h2 : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (n + 1))))
      (sum_left_inclusion k n 1 ≫
        (affine_space_reindex_iso (lifted_fin_sum_one_equiv.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.relative_dimension_comp_iso (affine_space_reindex_iso (lifted_fin_sum_one_equiv.{u} n) (Spec (CommRingCat.of k)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin (n + 1))))
      (reindex_comp_structure_morphism k (lifted_fin_sum_one_equiv.{u} n))
  have h_loc_20176 : affine_extension_morphism G n φ =
      φ.hom ≫ sum_left_inclusion k n 1 ≫
        (affine_space_reindex_iso (lifted_fin_sum_one_equiv.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h_loc_20176]
  exact h2.relative_dimension_iso_comp φ

def reindex_affine_chart (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : AffineTargetData k Y p) (n : ℕ)
    (φ : G.base_scheme ≅ affine_space k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ structure_morphism_2 k (ULift.{u, 0} (Fin n)) = G.structure_morphism_1) :
    AffineCoordinateMap G where
  unit_value := 1
  dim := n + 1
  toAffine := affine_extension_morphism G n φ
  bound_eq_refl := le_rfl
  one_le_dim := Nat.succ_le_succ (Nat.zero_le n)
  scheme_map_eq := closed_immersion_affine_embedding G n φ
  scheme_map_identity := affine_embedding_over_base G n φ hφ
  homogeneous_smul_eq := relative_dimension_affine_space eval2_smul_of_is_homogeneous G n φ

def affine_embedding_construction (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_23664 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] :
    AffineCoordinateMap (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) :=
  reindex_affine_chart eval2_smul_of_is_homogeneous (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex) ((h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end SchemeGeometry_7

end

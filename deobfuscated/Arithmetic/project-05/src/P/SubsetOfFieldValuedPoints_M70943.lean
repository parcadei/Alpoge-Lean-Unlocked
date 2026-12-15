import P.GeneratingPointFieldExtensionCondition_M99338

namespace AbelianSetting_1

namespace analytic_derivative_bound

open CategoryTheory AlgebraicGeometry

variable {K : Ground_1} {A : AbelianVariety_1 K}

theorem subset_of_field_valued_points {Y Z : Set A.X.left} (hY : IsClosed Y) (int_109 : IsClosed Z)
    (h : ∀ P : A.FieldValuedPoint (algebraMap K Algebraic_1), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) : Y ⊆ Z := by
  intro y hy
  by_contra h_loc_17408
  have := A.proper
  have : JacobsonSpace A.X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.X.hom
  obtain ⟨x, ⟨h_loc_9271, h_loc_21712⟩, hx⟩ := nonempty_inter_closedPoints (Z := Y ∩ Zᶜ) ⟨y, hy, h_loc_17408⟩
    (hY.isLocallyClosed.inter int_109.isOpen_compl.isLocallyClosed)
  have hfin : IsFinite (A.X.left.fromSpecResidueField x ≫ A.X.hom) := by
    have : IsClosedImmersion (A.X.left.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let ψ := Spec.preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom)
  have hψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfin
  letI : Algebra K (A.X.left.residueField x) := ψ.hom.toAlgebra
  have : Module.Finite K (A.X.left.residueField x) := hψ
  let φ : A.X.left.residueField x →ₐ[K] Algebraic_1 := IsAlgClosed.lift
  let P : A.FieldValuedPoint (algebraMap K Algebraic_1) :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ A.X.left.fromSpecResidueField x) (by
      change _ = Spec.map _
      rw [Category.assoc, ← Spec.map_preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom),
        ← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a)
  have hP : Set.range P.left ⊆ {x} := by
    rintro _ ⟨p, rfl⟩
    rw [← A.X.left.range_fromSpecResidueField x]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩⟩ : (Set.range P.left).Nonempty := ⟨_, IsLocalRing.closedPoint Algebraic_1, rfl⟩
  have hpx : P.left p = x := hP ⟨p, rfl⟩
  exact h_loc_21712 (hpx ▸ h P (hP.trans (Set.singleton_subset_iff.mpr h_loc_9271)) ⟨p, rfl⟩)

end analytic_derivative_bound

end AbelianSetting_1

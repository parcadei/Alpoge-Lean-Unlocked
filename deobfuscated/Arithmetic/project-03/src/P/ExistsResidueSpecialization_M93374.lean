import P.EquivariantCoordinateAlgebra_M95339

namespace int_106

open CategoryTheory AlgebraicGeometry MonObj

structure Abe_100 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] Abe_100.grp Abe_100.proper Abe_100.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : Abe_100 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev Abe_100.TorusCoordinateRealization (A : Abe_100 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def TranslatedFrame {A : Abe_100 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.TorusCoordinateRealization i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def exists_residue_specialization {k M : Equ_100} (h : k ≤ M) : compatible_group_actions M →* compatible_group_actions k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end int_106

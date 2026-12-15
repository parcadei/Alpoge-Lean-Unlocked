import P.Core_M06462
import P.WittCoordinateLift_M82723
import P.ExistsResidueSpecialization_M93374

namespace PairedCoreHypotheses

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain int_106
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : Equ_100}

def CommutingLefschetzData {A : Abe_100 K} {B : Abe_100 F} (φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B) : Prop :=
  ∃ f : pullback A.X.hom (specMap_1 (algebraMap K Alg_100)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMap_1 (algebraMap F Alg_100) ∧
    ∀ (P : TranslatedThresholdFamily A) (s : Spec (.of Alg_100) ⟶ pullback A.X.hom (specMap_1 (algebraMap K Alg_100))),
      s ≫ pullback.fst _ _ = P.derivation_compatibility_of_realizations → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).derivation_compatibility_of_realizations = s ≫ f

structure EquivariantAbelianHom {A B : Abe_100 K} (φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B) : Prop where
  alg : CommutingLefschetzData φ
  smul : ∀ (g : compatible_group_actions K) P, φ (g • P) = g • φ P

attribute [instance] TaggedMatrixPreservation.prime

variable [NumberField K]
end PairedCoreHypotheses

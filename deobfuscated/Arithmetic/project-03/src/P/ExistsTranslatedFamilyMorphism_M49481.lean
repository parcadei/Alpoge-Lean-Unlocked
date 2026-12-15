import P.Core_M09559
import P.WittLiftCompStructureMap_M18501
import P.WittCoordinateLift_M82723

namespace PairedCoreHypotheses.exists_dvd_of_box_dimension

open int_106 CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : Equ_100}

theorem exists_translated_family_morphism {A : Abe_100 K} {B : Abe_100 F} {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} : CommutingLefschetzData φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMap_1 (algebraMap K Alg_100)) ≫ specMap_1 (algebraMap F Alg_100))
      ⟶ B.X, ∀ (P : TranslatedThresholdFamily A) (s : spec (algebraMap F Alg_100) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.derivation_compatibility_of_realizations → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end PairedCoreHypotheses.exists_dvd_of_box_dimension

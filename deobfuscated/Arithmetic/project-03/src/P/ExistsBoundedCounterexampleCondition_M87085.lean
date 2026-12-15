import P.Core_M09559
import P.ExistsTranslatedFamilyMorphism_M49481
import P.ExistsNonzeroGenericPoint_M37638
import P.WittLiftCompStructureMap_M18501

namespace PairedCoreHypotheses

open NumberField int_106 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : Equ_100}

theorem commuting_lefschetz_data_id (A : Abe_100 K) : CommutingLefschetzData (AddMonoidHom.id (TranslatedThresholdFamily A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem CommutingLefschetzData.comp {A : Abe_100 K} {B : Abe_100 F} {C : Abe_100 M} {ψ : TranslatedThresholdFamily B →+ TranslatedThresholdFamily C}
    {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (hψ : CommutingLefschetzData ψ) (hφ : CommutingLefschetzData φ) : CommutingLefschetzData (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem CommutingLefschetzData.add {A : Abe_100 K} {B : Abe_100 F} {φ ψ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (hφ : CommutingLefschetzData φ)
    (hψ : CommutingLefschetzData ψ) : CommutingLefschetzData (φ + ψ) := by
  rw [exists_dvd_of_box_dimension.exists_translated_family_morphism] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem CommutingLefschetzData.exi_106 {A : Abe_100 K} {B : Abe_100 F} {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (hφ : CommutingLefschetzData φ) :
    CommutingLefschetzData (-φ) := by
  rw [exists_dvd_of_box_dimension.exists_translated_family_morphism] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end PairedCoreHypotheses

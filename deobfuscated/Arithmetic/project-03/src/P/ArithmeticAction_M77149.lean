import P.ExistsResidueSpecialization_M93374

namespace int_106.PrimeSpectrumGeometry

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : Abe_100 F} {i : F →+* Ω}

noncomputable def exists_independent_descent (ψ : bou_100 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def arithmeticAction_1 (A : Abe_100 F) (ψ : bou_100 (Set.range i)) : A.TorusCoordinateRealization i →* A.TorusCoordinateRealization i where
  toFun P := exists_independent_descent ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem translated_frame_iff_transcendental (ψ : bou_100 (Set.range i)) {P Q : A.TorusCoordinateRealization i} : TranslatedFrame ψ.1 P Q ↔ arithmeticAction_1 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end int_106.PrimeSpectrumGeometry

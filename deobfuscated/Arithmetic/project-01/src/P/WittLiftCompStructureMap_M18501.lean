import P.WittCoordinateLift_M82723

namespace PairedCoreHypotheses.exists_dvd_of_box_dimension

open int_106 CategoryTheory AlgebraicGeometry Limits MonObj

theorem spec_map_comp_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMap_1 g ≫ specMap_1 f = specMap_1 (g.comp f) := by
  simp only [specMap_1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem witt_lift_comp_structure_map {A : Abe_100 K} {i : K →+* R} (P : WittCoordinateLift A i) : P.derivation_compatibility_of_realizations ≫ A.X.hom = specMap_1 i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : Equ_100}
end PairedCoreHypotheses.exists_dvd_of_box_dimension

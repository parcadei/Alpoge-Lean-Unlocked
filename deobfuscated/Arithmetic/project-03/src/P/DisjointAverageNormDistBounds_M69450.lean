import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.WittLiftCompStructureMap_M18501

namespace PairedCoreHypotheses.maximal_valuation_difference

open int_106 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : Equ_100} {A : Abe_100 K} {B : Abe_100 F}

noncomputable abbrev disjoint_average_norm_dist_bounds (A : Abe_100 K) : Scheme.{0} :=
  pullback A.X.hom (specMap_1 (algebraMap K Alg_100))

instance : IsIntegral (disjoint_average_norm_dist_bounds A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def witt_lift_of_scheme_point (x : spec a ⟶ A.X) : WittCoordinateLift A a := Additive.ofMul x

theorem id_comp_algebra_map (K : Equ_100) : (RingHom.id Alg_100).comp (algebraMap K Alg_100) = algebraMap K Alg_100 := rfl

noncomputable def valuation_bound_of_derivation_stability (e : Alg_100 →+* Ω) (ha : e.comp (algebraMap K Alg_100) = a) (P : WittCoordinateLift A a) :
    Spec (.of Ω) ⟶ disjoint_average_norm_dist_bounds A :=
  pullback.lift P.derivation_compatibility_of_realizations (specMap_1 e) (by rw [exists_dvd_of_box_dimension.witt_lift_comp_structure_map, exists_dvd_of_box_dimension.spec_map_comp_2, ha])

@[reassoc] theorem pullback_lift_fst (e : Alg_100 →+* Ω) (ha : e.comp (algebraMap K Alg_100) = a) (P : WittCoordinateLift A a) :
    valuation_bound_of_derivation_stability e ha P ≫ pullback.fst _ _ = P.derivation_compatibility_of_realizations := pullback.lift_fst _ _ _

@[reassoc] theorem lift_comp_pullback_snd (e : Alg_100 →+* Ω) (ha : e.comp (algebraMap K Alg_100) = a) (P : WittCoordinateLift A a) :
    valuation_bound_of_derivation_stability e ha P ≫ pullback.snd _ _ = specMap_1 e := pullback.lift_snd _ _ _

theorem spec_map_id (R : Type) [CommRing R] : specMap_1 (RingHom.id R) = 𝟙 _ := by simp [specMap_1]

variable {φ φ' : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of Alg_100))

noncomputable def exists_level_compatible_map {e : Alg_100 →+* Ω} (ha : e.comp (algebraMap K Alg_100) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap_1 e) :
    spec a ⟶ Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMap_1 a
    rw [reassoc_of% hs, exists_dvd_of_box_dimension.spec_map_comp_2, ha])

end Add

end PairedCoreHypotheses.maximal_valuation_difference

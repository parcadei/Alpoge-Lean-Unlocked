import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.DisjointAverageNormDistBounds_M69450
import P.WittLiftCompStructureMap_M18501

namespace PairedCoreHypotheses.maximal_valuation_difference

open int_106 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : Equ_100} {A : Abe_100 K} {B : Abe_100 F}

theorem morphism_ext_of_sections {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of Alg_100)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of Alg_100) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def witt_lift_of_spec_map (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = specMap_1 a) : WittCoordinateLift A a :=
  witt_lift_of_scheme_point (Over.homMk m h)

theorem algebraic_over_generated_field_1 {f g : disjoint_average_norm_dist_bounds A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : TranslatedThresholdFamily A, valuation_bound_of_derivation_stability (RingHom.id Alg_100) (id_comp_algebra_map K) P ≫ f = valuation_bound_of_derivation_stability (RingHom.id Alg_100) (id_comp_algebra_map K) P ≫ g) : f = g := by
  refine morphism_ext_of_sections (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = valuation_bound_of_derivation_stability (RingHom.id Alg_100) (id_comp_algebra_map K) (witt_lift_of_spec_map (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [pullback_lift_fst]; rfl) (by rw [lift_comp_pullback_snd, spec_map_id, hs])
  rw [e]
  exact H _

variable {φ φ' : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B}

noncomputable def derivation_compatibility_of_realizations (h : CommutingLefschetzData φ) : disjoint_average_norm_dist_bounds A ⟶ B.X.left := h.choose

@[reassoc] theorem lefschetz_map_comp_structure (h : CommutingLefschetzData φ) :
    derivation_compatibility_of_realizations h ≫ B.X.hom = pullback.snd _ _ ≫ specMap_1 (algebraMap F Alg_100) := h.choose_spec.1

theorem derivation_compatibility_natural (h : CommutingLefschetzData φ) (P : TranslatedThresholdFamily A) : valuation_bound_of_derivation_stability (RingHom.id Alg_100) (id_comp_algebra_map K) P ≫ derivation_compatibility_of_realizations h = (φ P).derivation_compatibility_of_realizations :=
  (h.choose_spec.2 P _ (pullback_lift_fst _ _ _) (by rw [lift_comp_pullback_snd, spec_map_id])).symm

noncomputable def transport_witt_lift (h : CommutingLefschetzData φ) (e : Alg_100 →+* Ω) (ha : e.comp (algebraMap K Alg_100) = a)
    (hb : e.comp (algebraMap F Alg_100) = b) (P : WittCoordinateLift A a) : WittCoordinateLift B b :=
  witt_lift_of_spec_map (valuation_bound_of_derivation_stability e ha P ≫ derivation_compatibility_of_realizations h) (by
    rw [Category.assoc, lefschetz_map_comp_structure, lift_comp_pullback_snd_assoc, exists_dvd_of_box_dimension.spec_map_comp_2, hb])

theorem base_change_id_apply (h : CommutingLefschetzData φ) (P : TranslatedThresholdFamily A) : transport_witt_lift h (RingHom.id Alg_100) (id_comp_algebra_map K) (id_comp_algebra_map F) P = φ P :=
  WittCoordinateLift.ext (derivation_compatibility_natural h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of Alg_100))

noncomputable def val (h : CommutingLefschetzData φ) (x : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X) :
    Over.mk (t ≫ specMap_1 (algebraMap F Alg_100)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ derivation_compatibility_of_realizations h) ((Category.assoc _ _ _).trans (by
    rw [lefschetz_map_comp_structure, pullback.lift_snd_assoc]; rfl))

theorem over_morphism_spec_compatibility (h : CommutingLefschetzData φ) {e : Alg_100 →+* Ω} (ha : e.comp (algebraMap K Alg_100) = a)
    (hb : e.comp (algebraMap F Alg_100) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap_1 e)
    (x : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X) :
    exists_level_compatible_map t hb s hs ≫ val t h x =
      (transport_witt_lift h e ha hb (witt_lift_of_scheme_point (exists_level_compatible_map t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ derivation_compatibility_of_realizations h = valuation_bound_of_derivation_stability _ _ _ ≫ derivation_compatibility_of_realizations h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback_lift_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, lift_comp_pullback_snd, hs]

theorem residue_congr_mul [LocallyOfFiniteType t] [IsReduced T] (h : CommutingLefschetzData φ)
    (x y : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine morphism_ext_of_sections t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMap_1 (RingHom.id Alg_100) := by rw [hs, spec_map_id]
  have k : exists_level_compatible_map t (id_comp_algebra_map F) s hs' ≫ val t h (x * y) =
      exists_level_compatible_map t (id_comp_algebra_map F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, over_morphism_spec_compatibility t h (id_comp_algebra_map K), over_morphism_spec_compatibility t h (id_comp_algebra_map K),
      over_morphism_spec_compatibility t h (id_comp_algebra_map K), base_change_id_apply, base_change_id_apply, base_change_id_apply, MonObj.comp_mul]
    exact congrArg WittCoordinateLift.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem point_transport_add (h : CommutingLefschetzData φ) (e : Alg_100 →+* Ω) (ha : e.comp (algebraMap K Alg_100) = a)
    (hb : e.comp (algebraMap F Alg_100) = b) (P Q : WittCoordinateLift A a) :
    transport_witt_lift h e ha hb (P + Q) = transport_witt_lift h e ha hb P + transport_witt_lift h e ha hb Q := by
  let u : disjoint_average_norm_dist_bounds A ⟶ Spec (.of Alg_100) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of Alg_100) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (disjoint_average_norm_dist_bounds A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMap_1 (algebraMap K Alg_100)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (valuation_bound_of_derivation_stability e ha P) (valuation_bound_of_derivation_stability e ha Q)
    ((lift_comp_pullback_snd _ _ _).trans (lift_comp_pullback_snd _ _ _).symm)
  have hs : s ≫ t = specMap_1 e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_comp_pullback_snd _ _ _)
  have hx : exists_level_compatible_map t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback_lift_fst _ _ _))
  have hy : exists_level_compatible_map t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (pullback_lift_fst _ _ _))
  have k := congrArg (exists_level_compatible_map t hb s hs ≫ ·) (residue_congr_mul t h x y)
  simp only [MonObj.comp_mul, over_morphism_spec_compatibility t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : CommutingLefschetzData φ) (e : Alg_100 →+* Ω) (ha : e.comp (algebraMap K Alg_100) = a)
    (hb : e.comp (algebraMap F Alg_100) = b) : WittCoordinateLift A a →+ WittCoordinateLift B b :=
  AddMonoidHom.mk' (transport_witt_lift h e ha hb) (point_transport_add h e ha hb)

theorem point_transport_base_change (h : CommutingLefschetzData φ) {e : Alg_100 →+* Ω} (ha : e.comp (algebraMap K Alg_100) = a)
    (hb : e.comp (algebraMap F Alg_100) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : Alg_100 →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K Alg_100) = a') (h_loc_13971 : e'.comp (algebraMap F Alg_100) = b') (P : WittCoordinateLift A a) :
    WittCoordinateLift.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' h_loc_13971 (WittCoordinateLift.map A ψ ha' P) := by
  apply WittCoordinateLift.ext
  change specMap_1 ψ ≫ valuation_bound_of_derivation_stability _ _ _ ≫ derivation_compatibility_of_realizations h = valuation_bound_of_derivation_stability _ _ _ ≫ derivation_compatibility_of_realizations h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback_lift_fst, pullback_lift_fst]; rfl
  · rw [Category.assoc, lift_comp_pullback_snd, lift_comp_pullback_snd, exists_dvd_of_box_dimension.spec_map_comp_2, he]

theorem ext_map_witt_lift (h : CommutingLefschetzData φ) {e : Alg_100 →+* Ω} (ha : e.comp (algebraMap K Alg_100) = a)
    (hb : e.comp (algebraMap F Alg_100) = b) (P : TranslatedThresholdFamily A) :
    ext h e ha hb (WittCoordinateLift.map A e ha P) = WittCoordinateLift.map B e hb (φ P) := by
  rw [← base_change_id_apply h P]
  exact (point_transport_base_change h (id_comp_algebra_map K) (id_comp_algebra_map F) e ha hb rfl ha hb P).symm

noncomputable def exists_ring_maps_with_nilpotent_images (A : Abe_100 K) (g : compatible_group_actions K) : disjoint_average_norm_dist_bounds A ⟶ disjoint_average_norm_dist_bounds A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap_1 (g.1 : Alg_100 →+* Alg_100)) (by
    rw [Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, automorphism_fixes_base_map, pullback.condition])

theorem point_map_comp_refinement (g : compatible_group_actions K) {e e' : Alg_100 →+* Ω} (he : e.comp (g.1 : Alg_100 →+* Alg_100) = e')
    (ha : e.comp (algebraMap K Alg_100) = a) (ha' : e'.comp (algebraMap K Alg_100) = a) (P : WittCoordinateLift A a) :
    valuation_bound_of_derivation_stability e ha P ≫ exists_ring_maps_with_nilpotent_images A g = valuation_bound_of_derivation_stability e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [exists_ring_maps_with_nilpotent_images, Category.assoc, pullback.lift_fst, pullback_lift_fst, pullback_lift_fst]
  · rw [exists_ring_maps_with_nilpotent_images, Category.assoc, pullback.lift_snd, lift_comp_pullback_snd_assoc, lift_comp_pullback_snd, exists_dvd_of_box_dimension.spec_map_comp_2, he]

theorem galois_action_point_map (h : CommutingLefschetzData φ) {g : compatible_group_actions K} {g' : compatible_group_actions F} (hg : g.1 = g'.1) (P : TranslatedThresholdFamily A) :
    valuation_bound_of_derivation_stability (RingHom.id Alg_100) (id_comp_algebra_map K) (g • P) ≫ exists_ring_maps_with_nilpotent_images A g ≫ derivation_compatibility_of_realizations h = (g' • φ P).derivation_compatibility_of_realizations := by
  rw [← Category.assoc, point_map_comp_refinement g (e' := g.1) rfl (id_comp_algebra_map K) (automorphism_fixes_base_map g)]
  exact congrArg WittCoordinateLift.derivation_compatibility_of_realizations ((ext_map_witt_lift h (automorphism_fixes_base_map g) (hg ▸ automorphism_fixes_base_map g') P).trans (by
    apply WittCoordinateLift.ext
    change specMap_1 _ ≫ _ = specMap_1 _ ≫ _
    rw [hg]))

theorem pullback_point_comp_structure (h : CommutingLefschetzData φ) {g : compatible_group_actions K} {g' : compatible_group_actions F} (hg : g.1 = g'.1) :
    (exists_ring_maps_with_nilpotent_images A g ≫ derivation_compatibility_of_realizations h) ≫ B.X.hom = pullback.snd _ _ ≫ specMap_1 (algebraMap F Alg_100) := by
  rw [Category.assoc, lefschetz_map_comp_structure, exists_ring_maps_with_nilpotent_images, pullback.lift_snd_assoc, Category.assoc, exists_dvd_of_box_dimension.spec_map_comp_2, hg,
    automorphism_fixes_base_map]

end PairedCoreHypotheses.maximal_valuation_difference

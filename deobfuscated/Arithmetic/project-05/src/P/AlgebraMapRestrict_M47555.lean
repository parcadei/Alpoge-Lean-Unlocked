import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import P.ExistsBoundedCounterexampleCondition_M79665

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F}

noncomputable abbrev underlying_scheme (A : ProperIntegralVariety K) : Scheme.{0} :=
  pullback A.X.hom (spec_map_2 (algebraMap K rational_alg_closure))

instance : IsIntegral (underlying_scheme A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def base_change_point (x : spec_over_field a ⟶ A.X) : variety_base_change A a := Additive.ofMul x

theorem algebra_map_restrict (K : padic_galois_group) :
    (RingHom.id rational_alg_closure).comp (algebraMap K rational_alg_closure) = algebraMap K rational_alg_closure := rfl

noncomputable def lift_of_relations (e : rational_alg_closure →+* Ω) (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (P : variety_base_change A a) :
    Spec (.of Ω) ⟶ underlying_scheme A :=
  pullback.lift P.point_morphism (spec_map_2 e) (by
    rw [point_morphism_comp_structure, spec_map_comp_1, ha])

@[reassoc] theorem lift_of_relations_fst (e : rational_alg_closure →+* Ω) (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (P : variety_base_change A a) :
    lift_of_relations e ha P ≫ pullback.fst _ _ = P.point_morphism := pullback.lift_fst _ _ _

@[reassoc] theorem lift_of_relations_snd (e : rational_alg_closure →+* Ω) (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (P : variety_base_change A a) :
    lift_of_relations e ha P ≫ pullback.snd _ _ = spec_map_2 e := pullback.lift_snd _ _ _

theorem spec_map_id_2 (R : Type) [CommRing R] : spec_map_2 (RingHom.id R) = 𝟙 _ := by
  simp [spec_map_2]

variable {φ φ' : weierstrass_representation_space A →+ weierstrass_representation_space B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of rational_alg_closure))

noncomputable def spec_base_change_map {e : rational_alg_closure →+* Ω} (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_2 e) :
    spec_over_field a ⟶ Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = spec_map_2 a
    rw [reassoc_of% hs, spec_map_comp_1, ha])

end Add

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : padic_galois_group} {A : ProperIntegralVariety K} {B : ProperIntegralVariety F}

theorem morphism_eq_of_geometric_points {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of rational_alg_closure))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of rational_alg_closure) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def point_of_spec_morphism (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = spec_map_2 a) : variety_base_change A a :=
  base_change_point (Over.homMk m h)

theorem hom_ext_of_pointwise_eq {f g : underlying_scheme A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : weierstrass_representation_space A,
      lift_of_relations (RingHom.id rational_alg_closure) (algebra_map_restrict K) P ≫ f = lift_of_relations
      (RingHom.id rational_alg_closure) (algebra_map_restrict K) P ≫ g) : f = g := by
  refine morphism_eq_of_geometric_points (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = lift_of_relations (RingHom.id rational_alg_closure) (algebra_map_restrict K)
    (point_of_spec_morphism (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [lift_of_relations_fst]; rfl) (by rw [lift_of_relations_snd, spec_map_id_2, hs])
  rw [e]
  exact H _

variable {φ φ' : weierstrass_representation_space A →+ weierstrass_representation_space B}

noncomputable def induced_scheme_morphism (h : variety_map_condition φ) : underlying_scheme A ⟶ B.X.left := h.choose

@[reassoc] theorem base_change_hom_commutes (h : variety_map_condition φ) :
    induced_scheme_morphism h ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_2 (algebraMap F rational_alg_closure) :=
      h.choose_spec.1

theorem lift_comp_induced_morphism (h : variety_map_condition φ) (P : weierstrass_representation_space A) :
    lift_of_relations (RingHom.id rational_alg_closure) (algebra_map_restrict K) P ≫ induced_scheme_morphism h =
    (φ P).point_morphism :=
  (h.choose_spec.2 P _ (lift_of_relations_fst _ _ _) (by rw [lift_of_relations_snd, spec_map_id_2])).symm

noncomputable def map_variety_base_change (h : variety_map_condition φ) (e : rational_alg_closure →+* Ω)
    (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (hb : e.comp (algebraMap F rational_alg_closure) = b) (P : variety_base_change A a) : variety_base_change B b :=
  point_of_spec_morphism (lift_of_relations e ha P ≫ induced_scheme_morphism h) (by
    rw [Category.assoc, base_change_hom_commutes, lift_of_relations_snd_assoc, spec_map_comp_1,
      hb])

theorem base_change_id_apply_1 (h : variety_map_condition φ) (P : weierstrass_representation_space A) :
    map_variety_base_change h (RingHom.id rational_alg_closure) (algebra_map_restrict K)
    (algebra_map_restrict F) P = φ P :=
  variety_base_change.ext (lift_comp_induced_morphism h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of rational_alg_closure))

noncomputable def base_change_point_morphism (h : variety_map_condition φ)
    (x : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X) :
    Over.mk (t ≫ spec_map_2 (algebraMap F rational_alg_closure)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ induced_scheme_morphism h) ((Category.assoc _ _ _).trans (by
    rw [base_change_hom_commutes, pullback.lift_snd_assoc]; rfl))

theorem variety_map_base_change (h : variety_map_condition φ) {e : rational_alg_closure →+* Ω}
    (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (hb : e.comp (algebraMap F rational_alg_closure) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = spec_map_2 e)
    (x : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X) :
    spec_base_change_map t hb s hs ≫ base_change_point_morphism t h x =
      (map_variety_base_change h e ha hb (base_change_point (spec_base_change_map t ha s hs ≫ x))).point_morphism_1 := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ induced_scheme_morphism h = lift_of_relations _ _ _ ≫ induced_scheme_morphism h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, lift_of_relations_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, lift_of_relations_snd, hs]

theorem base_change_point_map_mul [LocallyOfFiniteType t] [IsReduced T] (h : variety_map_condition φ)
    (x y : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X) :
    base_change_point_morphism t h (x * y) = base_change_point_morphism t h x * base_change_point_morphism t h y := by
  apply Over.OverMorphism.ext
  refine morphism_eq_of_geometric_points t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = spec_map_2 (RingHom.id rational_alg_closure) := by rw [hs, spec_map_id_2]
  have k : spec_base_change_map t (algebra_map_restrict F) s hs' ≫ base_change_point_morphism t h (x * y) =
      spec_base_change_map t (algebra_map_restrict F) s hs' ≫
        (base_change_point_morphism t h x * base_change_point_morphism t h y) := by
    rw [MonObj.comp_mul, variety_map_base_change t h (algebra_map_restrict K),
      variety_map_base_change t h (algebra_map_restrict K),
      variety_map_base_change t h (algebra_map_restrict K), base_change_id_apply_1,
        base_change_id_apply_1, base_change_id_apply_1, MonObj.comp_mul]
    exact congrArg variety_base_change.point_morphism_1 (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem base_change_point_map_add (h : variety_map_condition φ) (e : rational_alg_closure →+* Ω)
    (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (hb : e.comp (algebraMap F rational_alg_closure) = b) (P Q : variety_base_change A a) :
    map_variety_base_change h e ha hb (P + Q) = map_variety_base_change h e ha hb P + map_variety_base_change h e ha hb Q := by
  let u : underlying_scheme A ⟶ Spec (.of rational_alg_closure) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of rational_alg_closure) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (underlying_scheme A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ spec_map_2 (algebraMap K rational_alg_closure)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (lift_of_relations e ha P) (lift_of_relations e ha Q)
    ((lift_of_relations_snd _ _ _).trans (lift_of_relations_snd _ _ _).symm)
  have hs : s ≫ t = spec_map_2 e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_of_relations_snd _ _ _)
  have hx : spec_base_change_map t ha s hs ≫ x = P.point_morphism_1 :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (lift_of_relations_fst _ _ _))
  have hy : spec_base_change_map t ha s hs ≫ y = Q.point_morphism_1 :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (lift_of_relations_fst _ _ _))
  have k := congrArg (spec_base_change_map t hb s hs ≫ ·) (base_change_point_map_mul t h x y)
  simp only [MonObj.comp_mul, variety_map_base_change t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def variety_base_change_add_hom (h : variety_map_condition φ) (e : rational_alg_closure →+* Ω)
    (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (hb : e.comp (algebraMap F rational_alg_closure) = b) : variety_base_change A a →+ variety_base_change B b :=
  AddMonoidHom.mk' (map_variety_base_change h e ha hb) (base_change_point_map_add h e ha hb)

theorem base_change_point_map_naturality (h : variety_map_condition φ) {e : rational_alg_closure →+* Ω}
    (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (hb : e.comp (algebraMap F rational_alg_closure) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : rational_alg_closure →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K rational_alg_closure) = a') (h_loc_13971 : e'.comp (algebraMap F rational_alg_closure) = b')
      (P : variety_base_change A a) :
    variety_base_change.map_abelian_variety_points B ψ hb' (variety_base_change_add_hom h e ha hb P) = variety_base_change_add_hom h e' ha'' h_loc_13971
      (variety_base_change.map_abelian_variety_points A ψ ha' P) := by
  apply variety_base_change.ext
  change spec_map_2 ψ ≫ lift_of_relations _ _ _ ≫ induced_scheme_morphism h = lift_of_relations _ _ _ ≫ induced_scheme_morphism h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, lift_of_relations_fst, lift_of_relations_fst]; rfl
  · rw [Category.assoc, lift_of_relations_snd, lift_of_relations_snd, spec_map_comp_1, he]

theorem map_points_base_change (h : variety_map_condition φ) {e : rational_alg_closure →+* Ω}
    (ha : e.comp (algebraMap K rational_alg_closure) = a)
    (hb : e.comp (algebraMap F rational_alg_closure) = b) (P : weierstrass_representation_space A) :
    variety_base_change_add_hom h e ha hb (variety_base_change.map_abelian_variety_points A e ha P) = variety_base_change.map_abelian_variety_points B e hb (φ P) := by
  rw [← base_change_id_apply_1 h P]
  exact (base_change_point_map_naturality h (algebra_map_restrict K) (algebra_map_restrict F) e ha hb
    rfl ha hb P).symm

noncomputable def variety_base_action (A : ProperIntegralVariety K) (g : number_field_extension_data_1 K) :
    underlying_scheme A ⟶ underlying_scheme A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_2
    (g.1 : rational_alg_closure →+* rational_alg_closure)) (by
    rw [Category.assoc, spec_map_comp_1, automorphism_comp_algebra_map, pullback.condition])

theorem lift_comp_galois_action (g : number_field_extension_data_1 K) {e e' : rational_alg_closure →+* Ω}
    (he : e.comp (g.1 : rational_alg_closure →+* rational_alg_closure) = e')
    (ha : e.comp (algebraMap K rational_alg_closure) = a) (ha' : e'.comp (algebraMap K rational_alg_closure) = a)
      (P : variety_base_change A a) :
    lift_of_relations e ha P ≫ variety_base_action A g = lift_of_relations e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [variety_base_action, Category.assoc, pullback.lift_fst, lift_of_relations_fst, lift_of_relations_fst]
  · rw [variety_base_action, Category.assoc, pullback.lift_snd, lift_of_relations_snd_assoc, lift_of_relations_snd,
      spec_map_comp_1, he]

theorem point_morphism_galois_compatibility (h : variety_map_condition φ) {g : number_field_extension_data_1 K} {g' : number_field_extension_data_1 F}
    (hg : g.1 = g'.1) (P : weierstrass_representation_space A) :
    lift_of_relations (RingHom.id rational_alg_closure) (algebra_map_restrict K)
      (g • P) ≫ variety_base_action A g ≫ induced_scheme_morphism h = (g' • φ P).point_morphism := by
  rw [← Category.assoc, lift_comp_galois_action g (e' :=
    g.1) rfl (algebra_map_restrict K) (automorphism_comp_algebra_map g)]
  exact congrArg variety_base_change.point_morphism ((map_points_base_change h (automorphism_comp_algebra_map g)
    (hg ▸ automorphism_comp_algebra_map g') P).trans (by
    apply variety_base_change.ext
    change spec_map_2 _ ≫ _ = spec_map_2 _ ≫ _
    rw [hg]))

theorem base_change_comp_structure_map (h : variety_map_condition φ) {g : number_field_extension_data_1 K}
    {g' : number_field_extension_data_1 F} (hg : g.1 = g'.1) :
    (variety_base_action A g ≫ induced_scheme_morphism h) ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_2
      (algebraMap F rational_alg_closure) := by
  rw [Category.assoc, base_change_hom_commutes, variety_base_action, pullback.lift_snd_assoc,
    Category.assoc, spec_map_comp_1, hg,
    automorphism_comp_algebra_map]

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : padic_galois_group}

theorem reduced_tensor_algebraic_closure (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L rational_alg_closure) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (spec_map_2 (algebraMap K rational_alg_closure)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := reduced_tensor_algebraic_closure (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L rational_alg_closure).hom

instance : Flat (spec_map_2 (algebraMap K rational_alg_closure)) := inferInstance

instance : Surjective (spec_map_2 (algebraMap K rational_alg_closure)) := inferInstance

theorem exists_galois_element_comp_embedding {Ω : Type} [Field Ω] {e e' : rational_alg_closure →+* Ω}
    (h : e.comp (algebraMap K rational_alg_closure) = e'.comp (algebraMap K rational_alg_closure)) :
    ∃ g : number_field_extension_data_1 K, e.comp (g.1 : rational_alg_closure →+* rational_alg_closure) = e' := by
  let _ : Algebra rational_alg_closure Ω := e.toAlgebra
  let φ : rational_alg_closure →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' rational_alg_closure).toRingEquiv, fun z hz =>
    (φ.restrictNormal' rational_alg_closure).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes rational_alg_closure x⟩

variable {A B : ProperIntegralVariety K} {φ : weierstrass_representation_space A →+ weierstrass_representation_space B}

theorem variety_hom_galois_invariant (h : EquivariantVarietyHom φ) (g : number_field_extension_data_1 K) :
    variety_base_action A g ≫ induced_scheme_morphism h.alg = induced_scheme_morphism h.alg :=
  hom_ext_of_pointwise_eq ((base_change_comp_structure_map h.alg rfl).trans
    (base_change_hom_commutes h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, point_morphism_galois_compatibility h.alg rfl,
      lift_comp_induced_morphism, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem variety_hom_eq_of_fst_eq (h : EquivariantVarietyHom φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ underlying_scheme A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ induced_scheme_morphism h.alg = b ≫ induced_scheme_morphism h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change spec_map_2 e₁ = _ at h₁
  change spec_map_2 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := exists_galois_element_comp_embedding (K := K) (e := e₁) (e' := e₂) (by
    have : spec_map_2 (e₁.comp (algebraMap K rational_alg_closure)) = spec_map_2
      (e₂.comp (algebraMap K rational_alg_closure)) := by
      rw [← spec_map_comp_1, ← spec_map_comp_1, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ variety_base_action A g := pullback.hom_ext
    (by rw [variety_base_action, Category.assoc, pullback.lift_fst, e])
    (by rw [variety_base_action, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      spec_map_comp_1])
  rw [this, Category.assoc, variety_hom_galois_invariant h]

theorem morphism_ext_on_points {u v : A.X ⟶ B.X} (h : ∀ P : weierstrass_representation_space A,
    P.point_morphism_1 ≫ u = P.point_morphism_1 ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (spec_map_2 (algebraMap K rational_alg_closure)))]
  refine hom_ext_of_pointwise_eq (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [lift_of_relations_fst_assoc, lift_of_relations_fst_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem exists_morphism_of_equivariant_hom (h : EquivariantVarietyHom φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).point_morphism_1 = P.point_morphism_1 ≫ f := by
  let p := pullback.fst A.X.hom (spec_map_2 (algebraMap K rational_alg_closure))
  have : IsLocallyNoetherian (underlying_scheme A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (spec_map_2 (algebraMap K rational_alg_closure)))
  have k : pullback.fst p p ≫ induced_scheme_morphism h.alg = pullback.snd p p ≫ induced_scheme_morphism h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact variety_hom_eq_of_fst_eq h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, base_change_hom_commutes, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (induced_scheme_morphism h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = induced_scheme_morphism h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, base_change_hom_commutes, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).point_morphism = P.point_morphism ≫ f
  rw [← lift_comp_induced_morphism h.alg, ← hf, lift_of_relations_fst_assoc]

end

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : padic_galois_group} {A B : ProperIntegralVariety K}

theorem spec_map_fixed_by_automorphism (g : number_field_extension_data_1 K) :
    spec_map_2 (g.1 : rational_alg_closure →+* rational_alg_closure) ≫ spec_map_2
      (algebraMap K rational_alg_closure) = spec_map_2 (algebraMap K rational_alg_closure) := by
  rw [spec_map_comp_1, automorphism_comp_algebra_map]

noncomputable def geometric_base_change_action (A : ProperIntegralVariety K) (g : number_field_extension_data_1 K) :
    pullback A.X.hom (spec_map_2 (algebraMap K rational_alg_closure)) ⟶ pullback A.X.hom
      (spec_map_2 (algebraMap K rational_alg_closure)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spec_map_2
    (g.1 : rational_alg_closure →+* rational_alg_closure)) (by
    rw [Category.assoc, spec_map_fixed_by_automorphism, pullback.condition])

noncomputable def base_change_pullback_morphism (P : weierstrass_representation_space A) :
    Spec (.of rational_alg_closure) ⟶ pullback A.X.hom (spec_map_2 (algebraMap K rational_alg_closure)) :=
  pullback.lift P.point_morphism (𝟙 _) ((point_morphism_comp_structure P).trans (Category.id_comp _).symm)

theorem galois_point_morphism_comp (g : number_field_extension_data_1 K) (P : weierstrass_representation_space A) :
    base_change_pullback_morphism (g • P) ≫ geometric_base_change_action A g = spec_map_2 (g.1 : rational_alg_closure →+* rational_alg_closure) ≫
      base_change_pullback_morphism P := by
  apply pullback.hom_ext
  · simp only [geometric_base_change_action, base_change_pullback_morphism, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [geometric_base_change_action, base_change_pullback_morphism, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem conjugate_point_hom {φ : weierstrass_representation_space A →+ weierstrass_representation_space B} (h : variety_map_condition φ)
    (g : number_field_extension_data_1 K) :
    variety_map_condition ((DistribSMul.toAddMonoidHom (weierstrass_representation_space B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (weierstrass_representation_space A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨geometric_base_change_action A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, geometric_base_change_action, pullback.lift_snd_assoc, Category.assoc,
      spec_map_fixed_by_automorphism]
  · obtain rfl : s = base_change_pullback_morphism (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, base_change_pullback_morphism, pullback.lift_fst]) (by
        rw [h₂, base_change_pullback_morphism, pullback.lift_snd])
    rw [← Category.assoc, galois_point_morphism_comp, Category.assoc,
      ← h _ (base_change_pullback_morphism (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end ExplicitBounds_1.AbelianVariety_1

end
